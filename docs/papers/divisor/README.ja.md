# 有限上田型と増大指数の下限

[ANNS V.4.6](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=746) · [小池・髙倉 定理 1.3 (2)](https://arxiv.org/abs/2612.26812) · [English](README.md)

[FiniteGrowthExample.lean](FiniteGrowthExample.lean) は、論文の公開補足資料にある定理 1.3 (2) の下限を、ANNS の有限型 `ANNS.ChapterIV.SmoothCurve.FiniteType Y m` で書く利用例です。補足資料の多様体用の検証環境で `Bridges.FiniteGrowth` を直接読み込みます。

連結複素曲面上の被約有効因子 $D$ の台 $Y$ が滑らかでコンパクトかつ連結とし、$Y$ に Kähler 近傍があり、法束にユニタリ平坦な局所枠を与えます。Lean では曲面の Hausdorff 性と第二可算性も明示します。有限型 $m$ は、$m>0$ で、位数 $m$ の定義関数系が存在し、位数 $m+1$ の系は存在しないという条件です。

$[D]$ に任意の滑らかな Hermitian 計量を入れ、標準切断のノルムを $r$ とします。$Y$ のある近傍から $Y$ を除いたところで滑らかかつ狭義多重劣調和な関数 $\Phi$ が存在し、$Y$ に近づくとき $\Phi\to+\infty$ と $\Phi=O(r^{-\beta})$ が成り立つような [指数 $\beta>0$](https://github.com/takayuki-koike-math/divisor-neighborhoods/blob/a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a/Bridges/GrowthV7.lean#L113-L125) を考えます。利用例の結論はその下限が $m$ に等しいことです。指数ごとに異なる近傍を取れます。下限の達成については主張しません。

## V.4.6 を使う箇所

- [前半 (i)](https://github.com/takayuki-koike-math/divisor-neighborhoods/blob/a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a/Bridges/FiniteUpper.lean#L79-L102) を使い、$m$ より大きい各指数で関数を得ます。
- [後半 (ii)](https://github.com/takayuki-koike-math/divisor-neighborhoods/blob/a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a/Bridges/FiniteLower.lean#L57-L93) は近傍を縮めたときの定数性を与えます。$0<\beta<m$ なら $\beta<b<m$ を取って $\Phi=o(r^{-b})$ を得るので、定数性が発散と矛盾します。
- 補足資料の [位数の対応](https://github.com/takayuki-koike-math/divisor-neighborhoods/blob/a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a/Bridges/FiniteGrowth.lean#L63-L82) と [法束の局所枠から出発する下限公式](https://github.com/takayuki-koike-math/divisor-neighborhoods/blob/a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a/Bridges/FiniteGrowth.lean#L139-L155) を有限型の場合に組み合わせます。

## 検証手順

Linux または WSL で Git、Elan、Python 3.10 以上を使います。このフォルダーで、先頭行を ANNS v0.89.0 のソースの絶対パスに変えて実行してください。[補足資料の公開版](https://github.com/takayuki-koike-math/divisor-neighborhoods/tree/a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a) は Lean `v4.37.0-rc1`、mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` を指定しています。

[依存先の照合表](sources-current.json) は、補足資料の [準備スクリプト](https://github.com/takayuki-koike-math/divisor-neighborhoods/blob/a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a/Bridges/prepare.py) が多様体関係の証明全体からたどる ANNS の 7,928 モジュールに対応します。補足資料付属の照合表と異なるのは `ANNS.ChapterIII` と `ANNSUeda` の 2 群です。以下では新しく作る一時コピーでのみ照合表を差し替えます。準備スクリプトと全ての Lean ファイルはそのまま使い、照合に合格すると検証用のディレクトリができます。

```sh
anns=/absolute/path/to/anns-lean
set -eu
example=$PWD
work=$(mktemp -d)
git clone https://github.com/takayuki-koike-math/divisor-neighborhoods.git "$work/paper"
git -C "$work/paper" checkout --detach a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a
cp "$example/sources-current.json" "$work/paper/Bridges/sources.json"
python3 "$work/paper/Bridges/prepare.py" --anns "$anns" --dest "$work/build"
cd "$work/build"
lake exe cache get
lake build Bridges.FiniteGrowth
lake env lean -DwarningAsError=true "$example/FiniteGrowthExample.lean"
```

`DivisorNeighborhoods.VersionSeven.Examples.finiteGrowthThreshold` の公理依存は `propext`、`Classical.choice`、`Quot.sound` です。
