# III.2.121　コンパクト複素多様体上の積分による Serre 双対

ANNS v1.2 p.473。入口は `import ANNS.ChapterIII.CompactSerreDuality`。
[利用例](../Examples/CompactSerreDuality.lean) と [依存・公理の検査](../Verification/CompactSerreDualityAudit.lean)。

## 有限局所自由層のまま使う

`open ANNS.ChapterIII.ComplexGeometry` の下で、コンパクト Hausdorff 空間上のアトラスを `A`、有限局所自由性の証明を `h : Modules.FiniteLocallyFree M` とする。

```lean
#check Serre.lemma_2_121_i
#check Serre.duality
#check Serre.duality_class
#check Serre.representatives
```

* (i) は `Serre.lemma_2_121_i h q`。全次数で有限次元かつ Hausdorff になる。アトラスの次元も層の階数も連結成分ごとに違ってよい。第二可算性は座標近傍の有限部分被覆から従う。
* (ii) は `Serre.duality h b q hq`。純次元 `b : A.Pure n` と `hq : q ≤ n` から、`Serre.Group A M q ≃L[ℂ] StrongDual ℂ (Serre.Group A (Serre.twist b M) (n-q))` を返す。存在命題は `Serre.lemma_2_121_ii`。

## 束表示と代表元

* `ANNS.ChapterIII.ComplexGeometry.Serre.forRank b h q hq` が II.3.61 の層コホモロジーから相手の強双対への連続複素線形同型を返す。純次元の証明 `b : A.Pure n`、`h : Modules.Rank M r`、`hq : q ≤ n` を渡す。階数 0、次元 0、両端の次数を含む。
* `Serre.Group A M q` は `(Underlying.D _ q).obj M` に定数切断を通じて複素係数と有限次元の自然な位相を付けた型。`Group.raw` が元の型との同一視を与え、`Serre.topComparison` は滑らかな閉形式の商位相との同型を与える。`Serre.twist b M` は II.3 の `InternalHom.dual` とテンソル積で作った Ωⁿ ⊗ M*。
* `Serre.induced e g hq` は任意の層同型 `e : M ≅ E.sheaf` を使う版。`Serre.induced_class` が二つの閉形式の代表における値を ∫ β ∧ α と同定する。`Serre.induced_metric` は補助 Hermitian 計量を変えても写像が変わらないことを示す。`Tangent.Hermitian.choose` により計量自体の存在も証明した。
* `HolBundle.Presentation.Partners` の `dolIso` と `topIso` は、任意の相補二重次数に対して代数的な同型と商位相での連続線形同型を与える。標準双対束の場合は `Partners.evaluation E.data` を使う。

## 証明の要点

任意の正則枠に対応する双対枠を作り、遷移係数の逆転置で積の座標依存性が消えることを証明する。III.2.105 の Hodge 星作用素と計量による双対化の合成が `Partners.beta` である。`beta_normalization` は点ごとの積を、`integrate_beta` はその積分を L² 内積と照合する。`integrate_dbar` と積分の計量独立性はコンパクトな台を持つ場合まで扱う。

III.2.120 の直交性と Stokes を使い、調和代表の β が閉形式になることを示す。両側で同じ議論を用い、mathlib の `LinearMap.liftQ₂` で積分を商に降ろし、`LinearMap.IsPerfPair.of_injective` で完全双対を得る。調和代表と有限次元性には独立に証明済みの Cartan–Serre 有限性を使う。Kähler 条件や追加の公理は使わない。

階数が成分によって異なる場合、`Serre.cover`、`disjoint`、`ranks_finite` で有限開閉分解を得る。`onLocus` が各部分の制限層に対する双対同型を与える。II.3.103 の開閉部分への分解と Oka の有限写像の比較 `Oka.Grauert.FiniteComparison.linear` により `splitGroup` を得る。係数を同時に分けるため、`OnOpen.homIso` は内部 Hom の切断を両方向に制限・延長し、`OnOpen.canonicalLine` は制限した座標の Jacobian 行列式を照合する。II.3.108 でこれらを合わせた `OnOpen.dualTwist` が Ωⁿ ⊗ M* と制限の交換を与える。

`splitTwisted` と mathlib の `LinearMap.lsum` により、有限個の積分を足し合わせる。各部分の閉形式は `representatives` で選べる。任意のそのような選択に対し `duality_class` は大域的な値が ∑ᵢ ∫_{Xᵢ} βᵢ ∧ αᵢ と一致することを示す。Xᵢ は階数 i の開閉集合で、互いに交わらず X を覆う。空の空間もこの構成に含まれる。
