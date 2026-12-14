#!/usr/bin/env python3
"""Recreate the ANNS 1.2 inventory from a locally supplied PDF (pypdf + pdftotext).

Only identifiers, short headings, page numbers, and citation mentions are retained.
This command never embeds the book or changes the manually reviewed coverage file.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
KINDS = r'Theorem|Lemma|Proposition|Corollary|Definition|Remark|Example|Mini-Exercise|Question|Problem|Notation|Convention|Fact|Claim|Observation'
ROMAN = {1: 'I', 2: 'II', 3: 'III'}


def heading_pattern(ident, capture_kind=False):
    """Require a heading's terminating dot, not a reference such as '(i) below'."""
    kind = '(' + KINDS + ')' if capture_kind else '(?:' + KINDS + ')'
    return re.compile(r'^\s{0,6}' + kind + r'\s+' + re.escape(ident)
                      + r'(?=\.(?!\d)|\s+\((?:[^()]|\([^()]*\))*\)\.)', re.M)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pdf', required=True, type=Path)
    parser.add_argument('--pdftotext', default='pdftotext')
    parser.add_argument('--output', type=Path, default=ROOT/'docs/inventory.json')
    parser.add_argument('--exercises-output', type=Path, default=ROOT/'docs/exercises.json')
    args = parser.parse_args()
    from pypdf import PdfReader
    source = json.loads((ROOT/'docs/source.json').read_text(encoding='utf-8'))
    digest = hashlib.sha256(args.pdf.read_bytes()).hexdigest()
    if digest != source['sha256']:
        parser.error('PDF differs from the recorded ANNS 1.2 source; review version metadata first')
    references = json.loads((ROOT/'docs/references.json').read_text(encoding='utf-8'))
    known_refs = {r['key'] for r in references}
    reader = PdfReader(args.pdf)
    with tempfile.TemporaryDirectory() as tmp:
        text_path = Path(tmp)/'anns.txt'
        subprocess.run([args.pdftotext, '-raw', str(args.pdf), str(text_path)], check=True)
        pages = text_path.read_text(encoding='utf-8').split('\f')
    anchors = []
    for anchor, dest in reader.named_destinations.items():
        match = re.fullmatch(r'theorem\.([123])\.(\d+)\.(\d+)', anchor)
        if not match:
            continue
        c, s, n = map(int, match.groups())
        ident = f'{ROMAN[c]}.{s}.{n}'
        p = reader.get_destination_page_number(dest)
        pat = heading_pattern(ident)
        actual = next((q for q in (p, p+1, p-1) if 0 <= q < len(pages) and pat.search(pages[q])), None)
        if actual is None:
            raise ValueError(f'Unmatched PDF anchor: {ident}')
        anchors.append(((c, s, n), anchor, actual))
    anchors.sort()
    rows = []
    def solution_location(kind, ident):
        # ANNS prints one Appendix heading as "Mini-ExerciseI.3.3" without a space.
        pattern = re.compile(r'^\s{0,6}'+re.escape(kind)+r'\s*'+re.escape(ident)+r'\s*$', re.M)
        found = [p for p in range(805, len(pages)) if pattern.search(pages[p])]
        if len(found) > 1:
            raise ValueError(f'Ambiguous Appendix heading: {kind} {ident}: {found}')
        return dict(printed_page=found[0]+1-18, pdf_page=found[0]+1) if found else None
    for index, ((c, s, n), anchor, page) in enumerate(anchors):
        ident = f'{ROMAN[c]}.{s}.{n}'
        match = heading_pattern(ident, capture_kind=True).search(pages[page])
        endpage = anchors[index+1][2] if index+1 < len(anchors) else 603
        block = '\f'.join(pages[page:endpage+1])[match.start():]
        if index+1 < len(anchors):
            (nc, ns, nn), _, _ = anchors[index+1]
            nextid = f'{ROMAN[nc]}.{ns}.{nn}'
            stop = heading_pattern(nextid).search(block[1:])
            if stop:
                block = block[:stop.start()+1]
        first = re.sub(r'\s+', ' ', block[:1000]).strip()
        title = re.match(r'(?:'+KINDS+r')\s+'+re.escape(ident)+r'\s*\((.*?)\)\.', first)
        # Mentions include discussion between numbered items. They are NOT proof dependencies.
        mentions = set(re.findall(r'\[([^\]\s,]+)(?=[,\]])', block)) & known_refs
        crossrefs = set(re.findall(r'\b(?:I|II|III)\.\d+\.\d+\b', block)) - {ident}
        rows.append(dict(id=ident, kind=match.group(1), title=title.group(1) if title else '',
                         chapter=ROMAN[c], section=s, printed_page=page+1-18,
                         pdf_page=page+1, pdf_anchor=anchor,
                         references_mentioned=sorted(mentions), cross_references_mentioned=sorted(crossrefs),
                         reference_extraction='automatic mentions, including following discussion; not proof dependencies'))
        if match.group(1) == 'Mini-Exercise':
            rows[-1]['appendix_solution'] = solution_location('Mini-Exercise', ident)
    if len(rows) != 651:
        raise ValueError(f'Expected 651 numbered items, obtained {len(rows)}')
    minis = [row for row in rows if row['kind'] == 'Mini-Exercise']
    if len(minis) != 108 or any(row['appendix_solution'] is None for row in minis):
        raise ValueError('Expected 108 mini-exercises, each with an Appendix solution heading')
    args.output.write_text(json.dumps(rows, ensure_ascii=False, indent=2)+'\n', encoding='utf-8')
    exercises = []
    for anchor, dest in reader.named_destinations.items():
        match = re.fullmatch(r'chapterexercise\.([123])\.(\d+)', anchor)
        if not match:
            continue
        c, number = map(int, match.groups())
        source_id = f'{ROMAN[c]}.{number}'
        p = reader.get_destination_page_number(dest)
        pattern = re.compile(r'^\s{0,6}Exercise\s+'+re.escape(source_id)+r'\.(?=\s)', re.M)
        actual = next((q for q in (p, p+1, p-1) if 0 <= q < len(pages) and pattern.search(pages[q])), None)
        if actual is None:
            raise ValueError(f'Unmatched chapter-exercise anchor: {anchor}')
        exercises.append(dict(id=f'{ROMAN[c]}.Ex.{number}', display_id=f'Exercise {source_id}',
            kind='Exercise', title='', chapter=ROMAN[c], section=None, number=number,
            printed_page=actual+1-18, pdf_page=actual+1, pdf_anchor=anchor,
            appendix_solution=solution_location('Exercise', source_id),
            references_mentioned=[], cross_references_mentioned=[],
            reference_extraction='Not extracted for chapter-end exercises.'))
    exercises.sort(key=lambda r: (len(r['chapter']), r['number']))
    if len(exercises) != 13 or any(r['appendix_solution'] is None for r in exercises):
        raise ValueError('Expected 13 Chapter I–III end exercises, each with an Appendix solution heading')
    args.exercises_output.write_text(json.dumps(exercises, ensure_ascii=False, indent=2)+'\n', encoding='utf-8')
    print(f'Extracted {len(rows)} numbered items and {len(exercises)} chapter-end exercises; '
          'all PDF anchors matched; source SHA-256 verified.')


if __name__ == '__main__':
    main()
