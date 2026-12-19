# 式 (149) と p.458　曲率と重み

`import ANNS.ChapterIII.CurvatureWeights`。
`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric` に置いた。

- `psh_iff_curvature` は III.2.81 と III.1.7(iii) を使い、
  滑らかな局所重みの多重劣調和性を iΘₕ の各点での試験積による半正性に対応させる。
  次元 0 の曲率は零であり、行列判定も空の和で証明した。
- `strict_iff_curvature` は III.2.85 の狭義多重劣調和性を III.2.6 の正値性と照合する。
  どちらも III.2.23 の `curvature_of_weight` を使う。
- `weight_shift` は重なりでの差 −log |g|² の多重調和性を局所対数により示す。
  III.2.84 で両符号の多重劣調和性を得て、`psh_transfer` と `strict_transfer` で枠を変更する。
  `semipositive_iff_cover`、`positive_iff_cover` では各点で一つの局所枠を選べばよい。
