/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixPrimeInput
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSpecialization
public import DimensionGrowth.Statements.Cubics
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights
import all DimensionGrowth.Proofs.QuadraticForms.PointBounds.Quadrics
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The good-prime box estimate for six base-free quaternary quadrics applies after
reconstruction on the original height box. One certificate for its cubic
supplies both prime ideals. Scaling the equation keeps its geometric
normal system, even if the frame is defined over the algebraic closure. -/

public noncomputable section
open MvPolynomial Module NumberField Filter
open scoped Classical
namespace DimensionGrowth

/-- A scalar multiple of a cubic has the same geometric normal presentation:
rescale the source by a cube root in the algebraic closure. All conditions
on the quadratic outputs and residual cubic are thereby preserved. -/
theorem geomNormal_cubic_scale {K : Type} [Field K] {n t f : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) {a : K} (ha : a≠0)
    {P : NormalForms (Alg K) t f → Prop} (model : geomNormal F t f P) :
    geomNormal (a • F) t f P := by
  let φ := algebraMap K (Alg K)
  obtain ⟨s,root⟩ := IsAlgClosed.exists_pow_nat_eq (φ a) (by decide : 0<3)
  have ns : s≠0 := fun h ↦ (map_ne_zero φ).mpr ha (by simpa [h] using root.symm)
  obtain ⟨M,⟨L,onto,values⟩,mem⟩ := model
  let L' := L.comp (s • LinearMap.id)
  refine ⟨M,⟨L',?_,?_⟩,mem⟩
  · intro z
    obtain ⟨x,hx⟩ := onto z
    refine ⟨s⁻¹ • x,?_⟩
    change L (s • s⁻¹ • x)=z
    rw [smul_inv_smul₀ ns,hx]
  · intro x
    have scale : eval x (geometric (a • F))=eval (s • x) (geometric F) := by
      change eval x (map φ (a • F))=eval (s • x) (map φ F)
      rw [(hom.map φ).eval_smul,root]
      simp [smul_eq_C_mul]
    exact scale.trans (values (s • x))

/-- Choose two distinct primes avoiding the same original coefficient
certificate. The threshold depends on the norm exponent, the windows and
the prescribed lower bound on the second residue characteristic. -/
theorem goodReduction_primePair (good : Claim.goodReduction) (K : Type) [Field K] [NumberField K]
    (H α β : ℝ) (p₀ : ℕ) (oneH : 1≤H) (positive : 0<α) (separated : α<β) :
    ∃ B₀ : ℝ,∀ B≥B₀,∀ z : 𝓞 K,z≠0 → ((Ideal.span {z}).absNorm:ℝ)≤B^H →
      ∃ P Q : Ideal (𝓞 K),P∈primeDyad K (B^α) ∧ ∃ big : Q∈primeDyad K (B^β),
        P≠Q ∧ Ideal.Quotient.mk P z≠0 ∧ Ideal.Quotient.mk Q z≠0 ∧
        letI : Q.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field Q
        p₀<ringChar (𝓞 K ⧸ Q) := by
  obtain ⟨_,B₂,choose⟩ := good.2 K 0 H α oneH positive
  obtain ⟨B₃,size⟩ := eventually_atTop.mp <|
    ((tendsto_rpow_atTop (sub_pos.mpr separated)).eventually_gt_atTop (2:ℝ)).and
    ((tendsto_rpow_atTop (positive.trans separated)).eventually_gt_atTop ((p₀:ℝ)^finrank ℚ K))
  refine ⟨max 1 (max B₂ B₃),?_⟩
  intro B high z nz sz
  obtain ⟨one,time₂,time₃⟩ := (max_le_iff.trans (and_congr_right fun _ ↦ max_le_iff)).mp high
  obtain ⟨sep,large⟩ := size B time₃
  have bp := zero_lt_one.trans_le one
  let S : Finset (𝓞 K) := {z}
  have card : (S.card:ℝ)≤H := by simpa only [S,Finset.card_singleton,Nat.cast_one] using oneH
  have norm (v) (mem : v∈S) : v≠0 ∧ |(Algebra.norm ℚ (v:K):ℚ)|≤B^H := by
    obtain rfl : v=z := Finset.mem_singleton.mp mem
    simpa only [absNorm_span_eq_abs_fieldNorm] using And.intro nz sz
  obtain ⟨P,small,_,avoidP⟩ := (choose B time₂).2 S (B^α) card le_rfl norm
  obtain ⟨Q,big,_,avoidQ⟩ := (choose B time₂).2 S (B^β) card (Real.rpow_le_rpow_of_exponent_le one separated.le) norm
  have apart : Q≠P := by
    rintro rfl
    apply (not_lt_of_ge (big.2.2.1.trans small.2.2.2))
    calc
      2*B^α < B^(β-α)*B^α := mul_lt_mul_of_pos_right sep (Real.rpow_pos_of_pos bp _)
      _ = B^β := by rw [←Real.rpow_add bp,sub_add_cancel]
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  exact ⟨P,Q,small,big,apart.symm,
    fun hit ↦ avoidP z (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp hit),
    fun hit ↦ avoidQ z (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp hit),
    shiftPrime_largeCharacteristic K large big (Ideal.Quotient.mk Q) Ideal.mk_ker⟩

/-- Transfer an integral box estimate from two prescribed prime ideals to
all sufficiently large heights. Both residue maps preserve the same geometric
family using a single certificate for the original coefficients. -/
theorem cubicIntegralBox_of_residueEstimate (good : Claim.goodReduction)
    (K : Type) [Field K] [NumberField K] (n p₀ : ℕ)
    (family : (k : Type) → [Field k] → Poly k n → Prop)
    (α β : ℝ) (positive : 0 < α) (separated : α < β)
    (cert : ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2 ≤ T → F.IsHomogeneous 3 →
      (∀ i, integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → family K g → ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ) ≤ T^D ∧
        ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l), ρ z≠0 → geoForm 3 (map ρ F) ∧ family l (map ρ F))
    (primeBox : ∃ c > (0:ℝ), ∃ B₀ : ℝ, ∀ B≥B₀, ∀ P Q : Ideal (𝓞 K),
      P ∈ primeDyad K (B^α) → ∀ (big : Q ∈ primeDyad K (B^β)), P≠Q →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      p₀ < ringChar (𝓞 K ⧸ Q) → let G := map (Ideal.Quotient.mk Q) F
      geoForm 3 G → family (𝓞 K ⧸ Q) G →
      CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)))
    (A : ℝ) (hA : 1 ≤ A) :
    ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B≥B₀, ∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 →
      (∀ i, integralWidth (F.coeff i:K) (B^A)) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → family K g → CardBound (zeroBox g B) (C*B^((n:ℝ)-2)) := by
  obtain ⟨c,cp,B₁,box⟩ := primeBox
  obtain ⟨D,certificate⟩ := cert
  let H := max 1 (A*D)
  obtain ⟨B₂,choose⟩ := goodReduction_primePair good K H α β p₀ (le_max_left ..) positive separated
  refine ⟨c,cp,max 2 (max B₁ B₂),?_⟩
  intro B high F hom width G geo model
  obtain ⟨two,time₁,time₂⟩ := (max_le_iff.trans (and_congr_right fun _ ↦ max_le_iff)).mp high
  have one : 1≤B := by linarith
  have hT : 2≤B^A := two.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one hA)
  obtain ⟨z,nz,sz,keep⟩ := certificate F (B^A) hT hom width geo model
  rw [←Real.rpow_mul_natCast (zero_le_one.trans one)] at sz
  obtain ⟨P,Q,small,big,apart,avP,avQ,char⟩ := choose B time₂ z nz
    (sz.trans (Real.rpow_le_rpow_of_exponent_le one (le_max_right ..)))
  let : P.IsMaximal := small.2.1.isMaximal small.1
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field P
  let _ := Ideal.Quotient.field Q
  have kp := keep (𝓞 K ⧸ P) (Ideal.Quotient.mk P) avP
  have kq := keep (𝓞 K ⧸ Q) (Ideal.Quotient.mk Q) avQ
  exact box B time₁ P Q small big apart F hom kp.1.irreducible.ne_zero char kq.1 kq.2

/-- For a model of polynomial coefficient width, two distinct good prime
ideals exist in the prescribed windows for every sufficiently large box.
The large prime has residue characteristic greater than three. -/
theorem baseFreeNormal_integralBox (good : Claim.goodReduction)
    (K : Type) [Field K] [NumberField K] (n s f : ℕ) (α β : ℝ) (positive : 0<α) (separated : α<β)
    (primeBox : baseFreeNormalPrimeBox K n s f α β)
    (A : ℝ) (hA : 1≤A) :
    ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B≥B₀, ∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 →
      (∀ d, integralWidth (F.coeff d:K) (B^A)) →
      let G := map (algebraMap (𝓞 K) K) F
      geoForm 3 G → geomNormal G s f (fun M ↦ M.base=∅) →
      CardBound (zeroBox G B) (C*B^((n:ℝ)-2)) := by
  apply cubicIntegralBox_of_residueEstimate good K n 3 (fun _ _ G ↦ geomNormal G s f (fun M ↦ M.base=∅))
    α β positive separated _ primeBox A hA
  obtain ⟨D,cert⟩ := baseFreeNormal_reductionCertificate K n s f
  refine ⟨D,?_⟩
  intro F T big hom width g geo model
  obtain ⟨z,nz,sz,keep⟩ := cert F T big hom width geo model
  exact ⟨z,nz,sz,fun l _ ρ ne ↦ ⟨(keep l ρ ne).1,(keep l ρ ne).2.2⟩⟩

/-- A uniform integral-box estimate after cubic coefficient reconstruction
passes to the original relative projective height whenever the geometric
family is invariant under nonzero scalars. -/
theorem sharp_of_scaledIntegralBoxes (K : Type) [Field K] [NumberField K] (n : ℕ)
    (family : Poly K n → Prop)
    (scale : ∀ {F : Poly K n} {a : K},geoForm 3 F → a≠0 → family F → family (a • F))
    (count : ∀ A : ℝ, 1≤A → ∃ c > (0:ℝ), ∃ B₀ : ℝ, ∀ B≥B₀, ∀ F : Poly (𝓞 K) n,
      F.IsHomogeneous 3 → (∀ d,integralWidth (F.coeff d:K) (B^A)) →
      let G := map (algebraMap (𝓞 K) K) F
      geoForm 3 G → family G → CardBound (zeroBox G B) (c*B^((n:ℝ)-2))) :
    sharp K n (fun F _ ↦ family F) := by
  by_cases empty : n=0
  · subst n
    refine ⟨1,zero_lt_one,fun F _ B two _ ↦ ?_⟩
    have none : atHeight (hypersurface F) B=∅ := Set.eq_empty_iff_forall_notMem.mpr fun x _ ↦
      x.rep_ne_zero (funext fun i ↦ isEmptyElim i)
    rw [none]
    exact ⟨Set.finite_empty,by simp only [Set.ncard_empty,Nat.cast_zero]; positivity⟩
  let : Nonempty (Fin n) := ⟨⟨0,Nat.pos_of_ne_zero empty⟩⟩
  obtain ⟨v,rec⟩ := cubicCoefficient_reconstruction K n
  let t := 3*((n+2).choose 3-1)
  obtain ⟨A,hA,absorb⟩ := constant_times_power_bound (max 1 v) t
  obtain ⟨c,cp,B₀,integral⟩ := count A hA
  let idCoord := LinearEquiv.refl K (Vec K n)
  obtain ⟨M,mo,transfer⟩ := projectiveBoxInCoordinates idCoord
  let U := max M B₀
  let d := (n:ℝ)-2
  have uo : 1≤U := mo.trans (le_max_left ..)
  have up := zero_lt_one.trans_le uo
  refine ⟨max c v*U^d,mul_pos (cp.trans_le (le_max_left ..)) (Real.rpow_pos_of_pos up _),?_⟩
  intro F geo B two model
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  let T := U*B
  have large : B₀≤T := (le_max_right M B₀).trans (le_mul_of_one_le_right up.le one)
  have t₂ : 2≤T := two.trans (le_mul_of_one_le_left bp.le uo)
  have to₁ : 1≤T := by linarith
  have tp := zero_lt_one.trans_le to₁
  have bound : CardBound (zeroBox F T) (max c v*T^d) := by
    rcases rec T to₁ F geo with counted | ⟨a,na,coeff⟩
    · exact counted.weaken (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg tp.le _))
    let G := a • F
    have geom : geoForm 3 G := geoForm_scale geo na
    have sameModel := scale geo na model
    have power : v*T^t≤T^A := (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) v) (pow_nonneg tp.le _)).trans
      (by simpa only [Real.rpow_natCast] using absorb T t₂)
    have width : largeCoefficients G (T^A) := fun e he ↦ ⟨(coeff e he).1,fun z ↦ ((coeff e he).2 z).trans power⟩
    have height := Real.one_le_rpow to₁ (zero_le_one.trans hA)
    obtain ⟨P,eq,hom,_⟩ := integralFormModel G geom.1 height width
    have all (e) : integralWidth (P.coeff e:K) (T^A) := by
      rw [show (P.coeff e:K)=G.coeff e by rw [←eq,coeff_map]]
      by_cases he : e∈G.support
      · exact width e he
      rw [notMem_support_iff.mp he]
      exact ⟨isIntegral_zero,fun z ↦ by simp [finrank_pos.ne']; exact zero_le_one.trans height⟩
    have result := integral T large P hom all (eq ▸ geom) (eq ▸ sameModel)
    have same : zeroBox (map (algebraMap (𝓞 K) K) P) T=zeroBox F T := by
      rw [eq]
      ext x
      simp [G,zeroBox,smul_eq_C_mul,na]
    rw [same] at result
    exact result.weaken (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg tp.le _))
  have heights := transfer F geo.1 B one
  rw [show linearPullback idCoord.toLinearMap F=F from MvPolynomial.funext (fun x ↦ eval_linearPullback _ x F)] at heights
  have enlarged : zeroBox F (M*B) ⊆ zeroBox F T := fun x hx ↦
    ⟨⟨hx.1.1,fun i z ↦ (hx.1.2 i z).trans (mul_le_mul_of_nonneg_right (le_max_left ..) bp.le)⟩,hx.2⟩
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr (heights.trans (Set.ncard_le_ncard enlarged bound.1))).trans
    (bound.2.trans_eq ?_)⟩
  change max c v*(U*B)^d=max c v*U^d*B^(d+0)
  rw [Real.mul_rpow up.le bp.le,add_zero,mul_assoc]

/-- A pair of good primes for the same integral equation gives a uniform
projective estimate in the original height for every base-point-free
normal presentation, including presentations with vertex variables. -/
theorem baseFreeNormal_sharpOfPrimeBox (good : Claim.goodReduction)
    (K : Type) [Field K] [NumberField K] (n s f : ℕ) (α β : ℝ) (positive : 0<α) (separated : α<β)
    (box : baseFreeNormalPrimeBox K n s f α β) :
    sharp K n (fun F _ ↦ geomNormal F s f (fun M ↦ M.base=∅)) :=
  sharp_of_scaledIntegralBoxes K n _ (fun geo na model ↦ geomNormal_cubic_scale geo.1 na model)
    (baseFreeNormal_integralBox good K n s f α β positive separated box)

private theorem baseFreeSix_transferInput (K : Type) [Field K] [NumberField K]
    (box : baseFreeSixPrimeBox K) : baseFreeNormalPrimeBox K 10 4 6 (4/5) (6/5) := by
  obtain ⟨c,pos,B₀,count⟩ := box
  exact ⟨c,pos,B₀,fun B size P Q small big apart F hom nz char _ model ↦
    count B size P Q small big apart.symm F hom nz char model⟩

/-- The integral estimate for the ten coordinates in the count for six base-free quaternary quadrics. -/
theorem baseFreeSix_integralBox (good : Claim.goodReduction)
    (K : Type) [Field K] [NumberField K] (box : baseFreeSixPrimeBox K) (A : ℝ) (hA : 1≤A) :
    ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B≥B₀, ∀ F : Poly (𝓞 K) 10, F.IsHomogeneous 3 →
      (∀ d, integralWidth (F.coeff d:K) (B^A)) →
      let G := map (algebraMap (𝓞 K) K) F
      geoForm 3 G → geomNormal G 4 6 (fun M ↦ M.base=∅) →
      CardBound (zeroBox G B) (C*B^((10:ℝ)-2)) :=
  baseFreeNormal_integralBox good K 10 4 6 _ _ (by norm_num) (by norm_num)
    (baseFreeSix_transferInput K box) A hA

/-- The sharp projective estimate of the count for six base-free quaternary quadrics. -/
theorem baseFreeSix_sharpOfPrimeBox (good : Claim.goodReduction)
    (K : Type) [Field K] [NumberField K] (box : baseFreeSixPrimeBox K) :
    sharp K 10 (fun F _ ↦ geomNormal F 4 6 (fun M ↦ M.base=∅)) :=
  baseFreeNormal_sharpOfPrimeBox good K 10 4 6 _ _ (by norm_num) (by norm_num)
    (baseFreeSix_transferInput K box)

end DimensionGrowth
