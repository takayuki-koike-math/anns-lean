# Publication checklist

This is a Chapter I release candidate for [ANNS Lean](https://github.com/takayuki-koike-math/anns-lean).

- Preserve the [Apache 2.0 license](../LICENSE) and [third-party notices](THIRD_PARTY_NOTICES.md). The license covers the software. The lecture notes and reference PDFs are separate.
- Review [scope](CHAPTER_I.md), attribution and [citation metadata](../CITATION.cff).
- Check the release commit from a clean checkout. The [local record](VERIFICATION.md) identifies the cache used.
- Select a tag and test the downstream Lake example with the exact Git commit.
- Add the links to the [lecture page](https://tkoike.com/lecture/komaba2026/#notes) after checking public access.

After editing the catalog run `python3 scripts/build_index.py`, then `python3 scripts/search_index.py`. Check the result with `python3 scripts/verify.py` and `python3 scripts/search_index.py --check`. Update the search template version and counts when the snapshot changes.
