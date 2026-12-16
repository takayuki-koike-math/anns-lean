# 正則関数の芽と局所代数

ANNS v1.2 pp.377–384 にある III.1.26 と III.1.28–34 を扱います。定理番号からの入口は[索引](CHAPTER_III_LOOKUP.md)に、利用者側の小さい例は [LocalAlgebra.lean](../Examples/LocalAlgebra.lean) にあります。

## 対象と座標

中心を原点に移した正則関数の芽に `Oka.HolGerm V` を用います。有限次元の複素ノルム空間を取り、最後の変数を分けるところは `V × ℂ` です。たとえば `V = Fin k → ℂ` なら全体は k + 1 変数です。仮定のない添字の範囲は自然数で、零次元の点や次数ゼロの多項式も扱います。点の環と複素数体との同型は `Weierstrass.pointEquiv` です。

`Weierstrass.Regular f N` は最後の軸への制限の解析的位数です。`regular_iff` が III.1.26 の非零係数と Big O による表示との同値を証明し、`regular_ofFun_iff` は指定した代表元に移します。`Distinguished P N` はモニック、次数 N、中心での特殊化が X の N 乗という三条件です。`distinguished_iff` が原文の有限和を与えます。

## 証明の依存関係

1. 固定した Oka の `prepared_polynomial_factor` に対し、軸上での位数を計算して次数を同定します。二つの準備多項式は解析的に互いを割り切るので、`distinguished_dvd_iff` により多項式としても互いを割り切ります。モニック性から一致します。
2. 任意の正則関数の芽 g を f で割るには、まず f の準備多項式で g を割って単元部分を調整します。剰余の差が割り切れることから一意性を導きます。式 (131) は `Fin N` を用い、N = 0 の剰余は空和です。
3. 式 (133) は多項式の包含を商に降ろした代数同型です。式 (134) は係数列から剰余の類への線形同型です。`powerBasis_apply` は各基底ベクトルの像を、`proposition_1_31_module_symm` は逆写像を計算します。係数上の積を使うときは P による剰余を取ります。
4. 多項式の因子についての単元判定と、式 (133) が移す素元性を組み合わせます。次元に関する帰納法の一段では線形座標変換と準備定理を使い、既約元が素元であることを示します。分解の停止は `Oka.HolGerm.noetherian` と mathlib の `IsNoetherianRing.wfDvdMonoid` が与えます。
5. 各点 x では `Holomorphic.stalkEquiv x` で構造層の茎に移します。`HolStalk x` は固定版の層の茎そのものです。`open scoped ANNS.ChapterIII.HolStalk` とすると、元来の環の演算を使う可換環構造を利用できます。`theorem_1_33_factors` と `theorem_1_33_unique` はそれぞれ有限積と同伴を除いた一意性です。

原文では一般の除法から準備定理を導きます。ここでは Oka が独立に証明した準備定理を先に使っています。これにより III.1.27 に述べられた完備化とその評価を除法の仮定に加える必要がありません。[依存検査](../Verification/LocalAlgebraAudit.lean) は一般の除法と準備定理の間に循環がなく、これらの局所代数の証明に岡の第一連接定理が入らないことを確かめます。

## 利用例

```lean
import ANNS.ChapterIII.LocalAlgebra

open TopologicalSpace ANNS.ChapterIII
open scoped ANNS.ChapterIII.HolStalk

example {n : ℕ} (Ω : Opens (Fin n → ℂ)) (x : Ω) :
    UniqueFactorizationMonoid (HolStalk x) :=
  theorem_1_33 x
```

```sh
python3 scripts/lookup.py III.1.28 --lean
python3 scripts/lookup.py III.1.29 --lean
python3 scripts/lookup.py III.1.31 --lean --all
python3 scripts/lookup.py III.1.33 --lean --all
```
