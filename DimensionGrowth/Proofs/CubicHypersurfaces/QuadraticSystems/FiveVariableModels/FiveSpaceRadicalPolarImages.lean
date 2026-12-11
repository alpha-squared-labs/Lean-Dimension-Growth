/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalDifferences
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilKernelShifts
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.Quadrics
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.Algebra.FieldExtensions.ConjugateBoundaryFactors
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.SmoothConicFrames
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Funext

/-! An ambient count for a translation-invariant polar gives the desired
height in the image modulo U. The method works on the original n-variable
equation for every number field and every short-space rank. -/

public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth

/-- Translate a representative in every occupied class by a common
finite subset of U. The original box grows by a constant and the
disjoint contributions from different classes recover its height. -/
theorem quotientPolarImages_of_ambient (K : Type) [Field K] [NumberField K] (n : ℕ) (α D : ℝ)
    (hD : 0 < D) : ∃ C > (0:ℝ), ∀ (U : Submodule K (Vec K n)) (B : ℝ) (S Y : Set (Vec K n)),
      2 ≤ B → S ⊆ integralBox K n B → (∀ x ∈ S, ∀ h ∈ U, x+h ∈ Y) →
      (∀ b ≥ (2:ℝ), CardBound (Y ∩ integralBox K n b) (D*b^α)) →
      CardBound (U.mkQ '' S) (C*planeHeight U*B^(α-finrank K U)) := by
  classical
  obtain ⟨q,hq,c,hc,shifts⟩ := subspaceIntegral_shifts K n
  let m := (2:ℝ)^finrank ℚ K*q
  have hm : 1 ≤ m := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hq
  have mp := zero_lt_one.trans_le hm
  have cp := zero_lt_one.trans_le hc
  refine ⟨D*m^α*c,by positivity,?_⟩
  intro U B S Y hB box stable common
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  have jp : 0 < planeHeight U := Height.mulHeight_pos _
  obtain ⟨H,many,fit⟩ := shifts U B one
  let I := U.mkQ '' S
  choose rep inside image using fun y : I ↦ y.property
  let f (w : I × Vec K n) := rep w.1 + w.2
  have recover (y : I) (h) (hh : h ∈ H) : U.mkQ (f (y,h)) = y.val := by
    change U.mkQ (rep y+h) = y.val
    rw [map_add,image,show U.mkQ h = 0 from (Submodule.Quotient.mk_eq_zero U).mpr (fit h hh).1,add_zero]
  have maps : Set.MapsTo f (Set.univ ×ˢ (H : Set _)) (Y ∩ integralBox K n (m*B)) := by
    rintro ⟨y,h⟩ ⟨_,hh⟩
    have size (i) : integralWidth (rep y i+h i) (m*B) := by
      rw [show m*B=2^finrank ℚ K*(q*B) from mul_assoc ..]
      exact integralWidth_add_same (by positivity)
        ⟨(box (inside y)).1 i,fun v ↦ ((box (inside y)).2 i v).trans (le_mul_of_one_le_left bp.le hq)⟩
        ⟨(fit h hh).2.1 i,(fit h hh).2.2 i⟩
    exact ⟨stable _ (inside y) _ (fit h hh).1,⟨fun i ↦ (size i).1,fun i ↦ (size i).2⟩⟩
  have inj : (Set.univ ×ˢ (H : Set _)).InjOn f := by
    rintro ⟨x,h⟩ ⟨_,hh⟩ ⟨y,u⟩ ⟨_,hu⟩ eq
    have same : x=y := Subtype.ext ((recover x h hh).symm.trans ((congrArg U.mkQ eq).trans (recover y u hu)))
    subst y; exact Prod.ext rfl (add_left_cancel eq)
  have count := common (m*B) (hB.trans (le_mul_of_one_le_left bp.le hm))
  have upper := (Nat.cast_le (α:=ℝ)).mpr (Set.ncard_le_ncard_of_injOn _ maps inj count.1)
  rw [Set.ncard_prod,Set.ncard_univ,Nat.card_coe_set_eq,Set.ncard_coe_finset,Nat.cast_mul] at upper
  have finite : (integralBox K n B).Finite := (zeroBox_finite (0 : Poly K n) B one).subset (fun x hx ↦ ⟨hx,map_zero _⟩)
  have power : B^(α-finrank K U)*B^(finrank K U)=B^α := by
    rw [← Real.rpow_natCast B (finrank K U),← Real.rpow_add bp,sub_add_cancel]
  refine ⟨(finite.subset box).image _,le_of_mul_le_mul_right ?_ (pow_pos bp (finrank K U))⟩
  calc
    (I.ncard:ℝ)*B^(finrank K U) ≤ I.ncard*(c*planeHeight U*H.card) := mul_le_mul_of_nonneg_left many (Nat.cast_nonneg _)
    _ = (I.ncard*H.card)*(c*planeHeight U) := by ring
    _ ≤ (D*(m*B)^α)*(c*planeHeight U) := mul_le_mul_of_nonneg_right (upper.trans count.2) (by positivity)
    _ = (D*m^α*c)*planeHeight U*B^α := by rw [Real.mul_rpow mp.le bp.le]; ring
    _ = _ := by rw [← power]; ring

/-- Every polar in a linear singular space is invariant under all
translations by that space. This is the polar of the original cubic. -/
theorem singularSpace_radicalPolarShift {k : Type} [Field k] [CharZero k] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (A : Submodule k (Vec k n))
    (sing : (A : Set _) ⊆ singularCone F) {h u : Vec k n} (hh : h ∈ A) (hu : u ∈ A) (x : Vec k n) :
    eval (x+u) (polar F h) = eval x (polar F h) := by
  let M := quadricHessian k n (polar F h)
  obtain ⟨sym,_,val⟩ := quadricHessian_spec (cubicPolar_homogeneous hom h)
  have zero (z) (hz : z ∈ A) : gradientAt F z = 0 := funext (sing hz).2
  have kill := cubicGradient_add hom h u
  rw [zero _ (A.add_mem hh hu),zero _ hh,zero _ hu,zero_add,add_zero] at kill
  have vanish : M *ᵥ u = 0 := by
    change cubicHessianMap F h *ᵥ u = 0
    rw [cubicHessianMap_apply hom]; exact kill.symm
  have mixed : u ⬝ᵥ M *ᵥ x = 0 := sym.dotProduct_mulVec_comm.trans (by rw [vanish,dotProduct_zero])
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  rw [← val,← val]
  change (x+u) ⬝ᵥ M *ᵥ (x+u) = x ⬝ᵥ M *ᵥ x
  rw [mulVec_add,vanish,add_zero,add_dotProduct,mixed,add_zero]

/-- Geometrically integral quadratic polars already satisfy the full
per-difference bound on the quotient by any subspace of the radical. -/
theorem smallRadical_integralPolarImage (K : Type) [Field K] [NumberField K] (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (A U : Submodule K (Vec K n)) (B : ℝ) (S : Set (Vec K n)) (h : Vec K n),
      F.IsHomogeneous 3 → (A : Set _) ⊆ singularCone F → U ≤ A → h ∈ A → geoForm 2 (polar F h) →
      2 ≤ B → S ⊆ integralBox K n B →
      CardBound (U.mkQ '' {x ∈ S | eval x (polar F h)=0}) (C*planeHeight U*B^((n:ℝ)-finrank K U-2+η)) := by
  obtain ⟨D,hD,quadric⟩ := quadricZeroBox K n hη
  obtain ⟨C,hC,estimate⟩ := quotientPolarImages_of_ambient K n ((n:ℝ)-2+η) D hD
  refine ⟨C,hC,?_⟩
  intro F A U B S h hom sing sub ha geom hB box
  rw [show (n:ℝ)-finrank K U-2+η = ((n:ℝ)-2+η)-finrank K U by ring]
  apply estimate U B {x ∈ S | eval x (polar F h)=0} {x | eval x (polar F h)=0} hB (fun _ hx ↦ box hx.1)
  · exact fun x hx u hu ↦ (singularSpace_radicalPolarShift hom A sing ha (sub hu) x).trans hx.2
  · intro b hb
    exact (quadric _ geom b hb).subset fun _ hx ↦ ⟨hx.2,hx.1⟩

/-- A product of two nonunit factors of a quadratic has all coordinate
derivatives in their two-dimensional span. Hence rank at least three
implies irreducibility over every field extension. -/
theorem quadratic_geoForm_of_threeEffective {k : Type} [Field k] {n : ℕ} {Q : Poly k n}
    (hom : Q.IsHomogeneous 2) (rank : 3 ≤ effective Q) : geoForm 2 Q := by
  let E := Alg k
  let G := geometric Q
  have high : 3 ≤ effective G := (effective_baseChange (E:=E) Q) ▸ rank
  have nz : G ≠ 0 := by
    intro zero
    have sub : Submodule.span E (Set.range fun i ↦ pderiv i G) = ⊥ := bot_unique (Submodule.span_le.mpr
      (by rintro _ ⟨i,rfl⟩; simp [zero]))
    change 3 ≤ finrank E (Submodule.span E (Set.range fun i ↦ pderiv i G)) at high
    rw [sub,finrank_bot] at high; omega
  have deg := (hom.map (algebraMap k E)).totalDegree nz
  change G.totalDegree=2 at deg
  refine ⟨hom,fun unit ↦ (by have := (isUnit_iff_totalDegree_of_isReduced.mp unit).2; change G.totalDegree=0 at this; omega),
    ?_⟩
  intro a b eq
  by_contra! units
  have nonzero : a*b ≠ 0 := eq ▸ nz
  have pos (a : Poly E n) (na : a ≠ 0) (nu : ¬IsUnit a) : 0 < a.totalDegree := by
    by_contra! le
    have cst := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero le)
    have coeff : a.coeff 0 ≠ 0 := fun zero ↦ na (by rw [cst,zero,C_0])
    exact nu (cst ▸ coeff.isUnit.map C)
  have da := pos a (left_ne_zero_of_mul nonzero) units.1
  have db := pos b (right_ne_zero_of_mul nonzero) units.2
  have sum := totalDegree_mul_of_isDomain (left_ne_zero_of_mul nonzero) (right_ne_zero_of_mul nonzero)
  rw [← eq] at sum
  change G.totalDegree=a.totalDegree+b.totalDegree at sum
  obtain ⟨u,_,fa⟩ := affine_linear_of_degree_one a (by omega)
  obtain ⟨v,_,fb⟩ := affine_linear_of_degree_one b (by omega)
  let L := Fintype.linearCombination E ![a,b]
  have contained : Submodule.span E (Set.range fun i ↦ pderiv i G) ≤ L.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have aa : pderiv i a = C (u i) := by rw [fa,map_add,pderiv_C,pderiv_linForm,zero_add]
    have bb : pderiv i b = C (v i) := by rw [fb,map_add,pderiv_C,pderiv_linForm,zero_add]
    refine ⟨![v i,u i],?_⟩
    change L ![v i,u i] = pderiv i G
    rw [show G=a*b from eq,pderiv_mul,aa,bb]
    simp [L,Fintype.linearCombination_apply,Fin.sum_univ_two,smul_eq_C_mul]
    ring
  have small : effective G ≤ 2 := (Submodule.finrank_mono contained).trans
    (L.finrank_range_le.trans_eq (finrank_fin_fun E))
  omega

/-- Distinct conjugate factors force all rational zeros into the same
ground-field subspace of codimension at least two. -/
theorem conjugatePolar_rationalSubspace {K : Type} [Field K] {n : ℕ} (P : Poly K n)
    (M M' : Submodule (Alg K) (Vec (Alg K) n)) (distinct : M ≠ M')
    (dim : finrank (Alg K) M+1=n) (dim' : finrank (Alg K) M'+1=n)
    (σ : Alg K ≃ₐ[K] Alg K) (conj : extendVec (n:=n) σ.toRingHom '' (M:Set _) = (M':Set _))
    (split : ∀ x, eval x P=0 → extendVec (algebraMap K (Alg K)) x ∈ M ∨ extendVec (algebraMap K (Alg K)) x ∈ M') :
    ∃ V : Submodule K (Vec K n), finrank K V+2 ≤ n ∧ ∀ x, eval x P=0 → x ∈ V := by
  let V := planeFieldPoints K M
  have equal := planeFieldPoints_conjugate M M' σ conj
  have both (x : Vec K n) : x ∈ V ↔ x ∈ planeFieldPoints K M' := by
    change x ∈ planeFieldPoints K M ↔ _; rw [equal]
  have contained : baseSpace V ≤ M := Submodule.span_le.mpr fun _ ⟨x,hx,eq⟩ ↦ eq ▸ hx
  have contained' : baseSpace V ≤ M' := Submodule.span_le.mpr fun _ ⟨x,hx,eq⟩ ↦ eq ▸ (both x).mp hx
  have low := Submodule.finrank_mono contained
  rw [baseSpace_finrank] at low
  have rank : finrank K V+2 ≤ n := by
    by_contra! no
    have same : baseSpace V = M := Submodule.eq_of_le_of_finrank_eq contained ((baseSpace_finrank V).trans (by omega))
    have same' : baseSpace V = M' := Submodule.eq_of_le_of_finrank_eq contained' ((baseSpace_finrank V).trans (by omega))
    exact distinct (same.symm.trans same')
  exact ⟨V,rank,fun x zero ↦ (split x zero).elim id (fun hx ↦ (both x).mpr hx)⟩

/-- A polar supported over K on a subspace of codimension at least two
gives the required original quotient count. -/
theorem smallRadical_conjugatePolarImage (lattice : Claim.latticeMinima) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (A U : Submodule K (Vec K n)) (B : ℝ) (S : Set (Vec K n)) (h : Vec K n),
      F.IsHomogeneous 3 → (A : Set _) ⊆ singularCone F → U ≤ A → h ∈ A →
      (∃ V : Submodule K (Vec K n), finrank K V+2 ≤ n ∧ ∀ x, eval x (polar F h)=0 → x ∈ V) →
      2 ≤ B → S ⊆ integralBox K n B →
      CardBound (U.mkQ '' {x ∈ S | eval x (polar F h)=0}) (C*planeHeight U*B^((n:ℝ)-finrank K U-2+η)) := by
  obtain ⟨D,hD,pack⟩ := lattice K n
  obtain ⟨C,hC,estimate⟩ := quotientPolarImages_of_ambient K n ((n:ℝ)-2+η) D (zero_lt_one.trans_le hD)
  refine ⟨C,hC,?_⟩
  rintro F A U B S h hom sing sub ha ⟨V,dim,inc⟩ hB box
  rw [show (n:ℝ)-finrank K U-2+η = ((n:ℝ)-2+η)-finrank K U by ring]
  apply estimate U B {x ∈ S | eval x (polar F h)=0} (V:Set _) hB (fun _ hx ↦ box hx.1)
  · exact fun x hx u hu ↦ inc _ ((singularSpace_radicalPolarShift hom A sing ha (sub hu) x).trans hx.2)
  intro b hb
  have one : 1 ≤ b := by linarith
  let μ (i : Fin (finrank K V)) := relMinimum V (i.val+1)
  have unit (i) : 1 ≤ μ i := relMinimum_one_le V (by omega) i.isLt
  have bound := (pack V).2.2 0 b one
  apply (bound.subset (S:=(V:Set _) ∩ integralBox K n b) (fun x hx ↦ ⟨by simpa [translateSet] using hx.1,hx.2⟩)).weaken
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hD)
  calc
    (∏ i,max 1 (b/μ i)) ≤ ∏ _ : Fin (finrank K V), b := Finset.prod_le_prod₀
      (fun i _ ↦ zero_le_one.trans (le_max_left ..)) (fun i _ ↦ max_le one (div_le_self (zero_le_one.trans one) (unit i)))
    _ = b^(finrank K V) := Fin.prod_const ..
    _ ≤ _ := by
      rw [← Real.rpow_natCast b (finrank K V)]
      apply Real.rpow_le_rpow_of_exponent_le one
      have le : (finrank K V:ℝ)+2 ≤ n := by exact_mod_cast dim
      linarith

/-- For an irreducible quadratic in at most two effective variables,
all ground-field zeros are in its vertex, which has codimension two.
A zero outside the vertex would extend it to a rational hyperplane
on which the entire equation vanishes. -/
theorem nonsplitQuadric_vertexZeros {K : Type} [Field K] [NumberField K] {n : ℕ} {Q : Poly K n}
    (hom : Q.IsHomogeneous 2) (irr : Irreducible Q) (small : effective Q ≤ 2) :
    ∃ V : Submodule K (Vec K n), finrank K V+2 ≤ n ∧ ∀ x, eval x Q=0 → x ∈ V := by
  have proper (W : Submodule K (Vec K n)) (van : ∀ x ∈ W, eval x Q=0) : finrank K W+2 ≤ n := by
    have nz : W ≠ ⊤ := fun full ↦ irr.ne_zero (MvPolynomial.funext fun x ↦ (van x (full ▸ trivial)).trans (map_zero _).symm)
    have strict := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr nz)
    rw [finrank_top,finrank_fin_fun] at strict
    by_contra! large
    obtain ⟨a,na,ker,_⟩ := hyperplane_normal_height W (by omega)
    obtain ⟨G,eq⟩ := linForm_dvd_of_vanish a na Q fun v hv ↦ van v (ker ▸
      (show v ∈ LinearMap.ker (dotProductEquiv K _ a) from hv))
    have nh : linForm a ≠ 0 := by
      intro z
      apply na; funext i
      simpa [linForm,Pi.single_apply] using congrArg (eval (Pi.single i (1:K))) z
    have hl : (linForm a).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ (isHomogeneous_X K i).C_mul _
    have linear := hl.totalDegree nh
    have nonunit : ¬IsUnit (linForm a) := fun unit ↦ by
      have := (isUnit_iff_totalDegree_of_isReduced.mp unit).2; omega
    have con := (isUnit_iff_totalDegree_of_isReduced.mp ((irr.isUnit_or_isUnit eq).resolve_left nonunit)).2
    have deg := hom.totalDegree irr.ne_zero
    rw [eq] at deg
    have bound := totalDegree_mul (linForm a) G
    omega
  let D := Fintype.linearCombination K fun i ↦ pderiv i Q
  let V := LinearMap.ker D
  have dim : effective Q+finrank K V=n := (vertex_kernel_rank Q).2
  have origin : eval 0 Q=0 := by rw [eval_zero]; exact hom.coeff_eq_zero (d:=0) (by simp)
  have vanish (x) (hx : x ∈ V) : eval x Q=0 := by
    simpa only [one_smul,zero_add,origin] using eval_add_vertex Q (show x ∈ vertex Q from hx) 0 1
  have size := proper V vanish
  refine ⟨V,size,fun x root ↦ ?_⟩
  by_contra outside
  let W := V ⊔ K ∙ x
  have bigger : V < W := lt_of_le_of_ne le_sup_left fun eq ↦ outside
    (eq ▸ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x) : x ∈ W))
  have growth : finrank K V < finrank K W := Submodule.finrank_lt_finrank_of_lt bigger
  have bound : finrank K W+2 ≤ n := proper W (by
    rintro t ht
    obtain ⟨v,hv,z,hz,rfl⟩ := Submodule.mem_sup.mp ht
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [add_comm]
    have sh := eval_add_vertex Q (show v ∈ vertex Q from hv) (c • x) 1
    simpa only [one_smul,hom.eval_smul,root,mul_zero] using sh)
  omega

/-- All polar quadrics irreducible over K meet the per-difference
bound, with one constant before the equation and the displacement. -/
theorem smallRadical_nonsplitPolarImage (lattice : Claim.latticeMinima) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (A U : Submodule K (Vec K n)) (B : ℝ) (S : Set (Vec K n)) (h : Vec K n),
      F.IsHomogeneous 3 → (A : Set _) ⊆ singularCone F → U ≤ A → h ∈ A → Irreducible (polar F h) →
      2 ≤ B → S ⊆ integralBox K n B →
      CardBound (U.mkQ '' {x ∈ S | eval x (polar F h)=0}) (C*planeHeight U*B^((n:ℝ)-finrank K U-2+η)) := by
  obtain ⟨C₁,h₁,first⟩ := smallRadical_integralPolarImage K n η hη
  obtain ⟨C₂,_,second⟩ := smallRadical_conjugatePolarImage lattice K n η hη
  refine ⟨max C₁ C₂,h₁.trans_le (le_max_left ..),?_⟩
  intro F A U B S h hom sing sub ha irr hB box
  have bp : 0 < B := by linarith
  have jp : 0 < planeHeight U := Height.mulHeight_pos _
  have qh := cubicPolar_homogeneous hom h
  by_cases high : 3 ≤ effective (polar F h)
  · exact (first F A U B S h hom sing sub ha (quadratic_geoForm_of_threeEffective qh high) hB box).weaken
      (by gcongr; exact le_max_left ..)
  · exact (second F A U B S h hom sing sub ha (nonsplitQuadric_vertexZeros qh irr (by omega)) hB box).weaken
      (by gcongr; exact le_max_right ..)

end DimensionGrowth
