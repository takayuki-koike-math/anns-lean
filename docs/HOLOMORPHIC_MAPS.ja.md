# 複素空間の正則写像と閉部分空間

ANNS v1.2 pp.418–420、Appendix p.900 に対応する。[利用例](../Examples/HolomorphicMaps.lean) は `ANNS.ChapterIII.HolomorphicMaps` を読み込む。以下の名前は `ANNS.ChapterIII.ComplexGeometry` からの相対名。

## 射を作る、比較する

- III.2.33 の `DefiningIdeal.induces_iff` は、周囲の写像がイデアル層を引き戻すことと、商への射の一意な誘導を同値にする。茎で確認する場合は `DefiningIdeal.pulls_germs` を使う。
- III.2.34 の `LocalCoordinates.mini_exercise_2_34` は点を一つ取ると、近傍、周囲の正則写像、それが元の射を誘導するという証明 `Realizes` を返す。入力に座標切断の持ち上げを与える必要はない。`Realizes.all_germs` が全ての芽での等式、`pulls` と `pulls_germs` がイデアルの引き戻し、`unique` が商上で誘導される射の一意性である。周囲への延長自体は一意とは限らない。
- `LocalCoordinates.morphism_ext` は局所環が Noether 環である空間から領域への二つの射を、座標の引き戻しで比較する。複素空間なら `IsComplexSpace.noetherian` を渡せる。`FiniteTaylor.Parameters.approx` は誤差が極大イデアルの (k+1) 乗に入る総次数 k 以下の多項式を構成する。Appendix の証明に従い、I.5.15 で全次数の差を消す。無限和を環準同型が保存するという仮定は置いていない。

## 二重点と閉部分空間

- III.2.35 の `CpxSp.inclusion` は II.3 の複素局所環付き空間の圏への充満忠実な包含。`Atlas.DoublePoint.endEquiv` は二重点の全自己射を複素数 a で分類する。同じ点写像でも ε の像は aε になる。`scale_stalk` は実際の茎、`scale_eps` は大域切断、`scale_comp` は合成の公式。
- III.2.36 の `proposition_2_36` は一般の複素空間の構造層の連接性と閉部分空間の構成をまとめる。前半の `QuotientCoherence.project` は商での関係式を持ち上げ、元の定義方程式を追加してから関係式の生成元を射影する。後半の `IteratedQuotient.byLifts_comp` は二度の商と一度の商の同型を周囲への射と照合する。いずれも被約性を仮定しない。

[公理・依存検査](../Verification/HolomorphicMapsAudit.lean) では III.2.34 の有限 Taylor 多項式と Krull の共通部分定理、III.2.36 の Oka の第一連接定理への依存を調べる。
