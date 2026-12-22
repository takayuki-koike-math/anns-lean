# III.2.117　球全体の Dolbeault コホモロジーの消滅

ANNS v1.2 pp.469–470。入口は `import ANNS.ChapterIII.BallDolbeaultVanishing`。
[用例](../Examples/BallDolbeaultVanishing.lean) と [依存検査](../Verification/BallDolbeaultVanishingAudit.lean)。

`ComplexGeometry.Domains.example_2_117` が本文の結論である。`ball n R` は ∑ᵢ |zᵢ|² < R² を満たす点の集合。`ball_solve` と `ball_solve_current` は、球上の正則ベクトル束についても同じ球全体で ∂̄ の原始形式を与える。

## 証明の経路

1. 内積から得る複素線型関数と二乗和の評価により、コンパクト集合の正則凸包が同じ閉小球に入る。正則凸包の閉性には Oka の `Functions.hull_closed` を使った。
2. III.2.1 の `Atlas.modelIso` を通して `Oka.Stein.Thickening` を構成し、III.2.16 の正則ベクトル束の連接性と固定 Oka 版の定理 B を適用する。
3. `Dolbeault.additiveIso` は局所定数環の加群としての分解の次数 0 と Ωᵖ(E) の加法層を同定する。II.3.66 と III.2.116 から結論を得る。

定理 B のこの適用は番号では後の III.2.162 と共通の証明を使う。固定 Oka の証明が III.2.117 に依存しないことを依存検査でも確認できる。原文の重み付き L² 証明や最小ノルム解についての付記はこの証明には不要である。新規外部入力なし。
