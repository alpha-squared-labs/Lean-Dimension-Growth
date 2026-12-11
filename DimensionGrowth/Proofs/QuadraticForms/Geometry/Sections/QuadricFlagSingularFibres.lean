/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricComponentRank
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.SingularCurveSections
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension

/-! Singular points away from the normal hyperplane in the quadric-span count in effective rank at least ten.
Modulo the span of the quadric, each nonempty fibre lies in a single
translate of the radical. This treats every transverse rank at least five. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [NeZero (2:k)] {n R : ℕ}

/-- Polarizing the gradient along the span recovers the complete
vector-valued Hessian pairing on that span. -/
theorem normalGradient_hessianPair {F : Poly k n} (hom : F.IsHomogeneous 3)
    {S : Submodule k (Vec k n)} {Q : Mat k n} (sym : Q.IsSymm) {y : Vec k n}
    (grad : ∀ x ∈ S, ∀ i, eval x (pderiv i F) = quad Q x * y i) {x v : Vec k n}
    (hx : x ∈ S) (hv : v ∈ S) : (hessian F x) *ᵥ v = (2*(x ⬝ᵥ Q *ᵥ v)) • y := by
  have expand : quad Q (x+v) = quad Q x + 2*(x ⬝ᵥ Q *ᵥ v) + quad Q v := by
    change (x+v) ⬝ᵥ Q *ᵥ (x+v) = _
    rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,sym.dotProduct_mulVec_comm (x := v) (y := x)]
    change _ = x ⬝ᵥ Q *ᵥ x + 2*(x ⬝ᵥ Q *ᵥ v) + v ⬝ᵥ Q *ᵥ v
    ring
  ext i
  have eq := congrFun (cubicGradient_add hom x v) i
  change eval (x+v) (pderiv i F) = eval x (pderiv i F) + _ + eval v (pderiv i F) at eq
  rw [grad _ (S.add_mem hx hv),grad _ hx,grad _ hv,expand] at eq
  change _ = (2 * (x ⬝ᵥ Q *ᵥ v)) * y i
  linear_combination -eq

omit [NeZero (2:k)] in
theorem cubicHessian_triple_swap {F : Poly k n} (hom : F.IsHomogeneous 3) (x z v : Vec k n) :
    z ⬝ᵥ (hessian F x) *ᵥ v = x ⬝ᵥ (hessian F z) *ᵥ v := by
  rw [cubicHessian_mul_swap hom x v,(hessian_isSymm F v).dotProduct_mulVec_comm,
    cubicHessian_mul_swap hom v z]

/-- Two singular points in one quotient fibre off H differ by an
element of the full radical of the transverse form on S. -/
theorem normalFlag_singularDifference {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) {p x : Vec k n}
    (hp : p ∈ singularCone F) (hx : x ∈ singularCone F) (outside : p ∉ H)
    (same : x-p ∈ S) : x-p ∈ A := by
  obtain ⟨_,incl,_,y,Q,_,sym,hyper,grad,rad,_⟩ := flag
  let v := x-p
  have lift : p+v=x := by dsimp only [v]; abel
  have gv : gradientAt F v = quad Q v • y := funext (grad v same)
  have van (w : Vec k n) (hw : w ∈ singularCone F) : gradientAt F w = 0 := funext hw.2
  have eq := cubicGradient_add hom p v
  rw [lift,van _ hx,van _ hp,zero_add,gv] at eq
  have ny : p ⬝ᵥ y ≠ 0 := by
    intro zero
    apply outside
    change p ∈ (H : Set _)
    rw [hyper]
    exact (dotProduct_comm _ _).trans zero
  change v ∈ (A : Set _)
  rw [rad]
  refine ⟨same,fun z hz ↦ ?_⟩
  have yz : z ⬝ᵥ y = 0 := by
    have h : z ∈ (H : Set _) := incl hz
    rw [hyper] at h
    exact (dotProduct_comm _ _).trans h
  have e := congrArg (fun w ↦ z ⬝ᵥ w) eq
  simp only [dotProduct_zero,dotProduct_add,dotProduct_smul,smul_eq_mul,yz,mul_zero,add_zero] at e
  rw [cubicHessian_triple_swap hom p z v,normalGradient_hessianPair hom sym grad hz same,
    dotProduct_smul,smul_eq_mul] at e
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right ny)).resolve_left (NeZero.ne (2:k))

omit [NeZero (2:k)] in
theorem fibreDimension_of_sub_mem [Infinite k] (U : Submodule k (Vec k n)) (T : Set (Vec k n))
    (same : ∀ x ∈ T, ∀ z ∈ T, x-z ∈ U) : dimAtMost T (finrank k U) := by
  rcases T.eq_empty_or_nonempty with empty | ⟨z,hz⟩
  · exact Or.inl empty
  let b := finBasis k (Vec k n ⧸ U)
  let q := b.equivFun.toLinearMap.comp U.mkQ
  have ker : q.ker = U := by
    ext x
    change b.equivFun (U.mkQ x) = 0 ↔ x ∈ U
    rw [b.equivFun.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero U
  have sub : T ⊆ {x | q x = q z} := by
    intro x hx
    apply sub_eq_zero.mp
    rw [← map_sub]
    change x-z ∈ q.ker
    rw [ker]
    exact same x hx z hz
  have dim := affineLinearFibre_dimension q (q z)
  rw [ker] at dim
  exact dimAtMost_subset sub dim

omit [NeZero (2:k)] in
theorem normalFlag_singularOff_constructible {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) :
    ∃ b, complexity (singularCone F \ (H : Set _)) b := by
  let T := singularCone F \ (H : Set _)
  obtain ⟨y,_,_,_,hyper,_,_,_⟩ := flag.2.2.2
  let D := linForm y
  have value (x : Vec k n) : eval x D = dot y x := by simp [D,linForm,dot]
  let O : Chart k n := ⟨[],[D]⟩
  have cut : O.bounded (D.totalDegree+1) := by simp [O,Chart.bounded]
  have repr : T = singularCone F ∩ O.carrier := by
    ext z
    simp only [T,Set.mem_sdiff,Set.mem_inter_iff,hyper,Set.mem_ofPred_eq,O,Chart.carrier,
      List.not_mem_nil,false_implies,forall_const,List.mem_singleton,forall_eq,value]
    tauto
  exact ⟨_,repr ▸ (singularChart_carrier F ▸
    Chart.complexity_carrier (singularChart_bounded_general hom.totalDegree_le)).inter (Chart.complexity_carrier cut)⟩

omit [NeZero (2:k)] in
theorem linearProjection_fibre_dimension [IsAlgClosed k] {m e : ℕ}
    (T : Set (Vec k n)) (ct : ∃ b, complexity T b) (L : Vec k n →ₗ[k] Vec k m)
    (fib : ∀ w, dimAtMost {x ∈ T | L x = w} e) :
    affineDim T ≤ affineDim (L '' T) + e := by
  let l (i : Fin m) := linearPullback L (X i)
  have ev (z : Vec k n) (i : Fin m) : eval z (l i) = L z i := (eval_linearPullback ..).trans (eval_X ..)
  have dim := constructible_fibre_dimension T ct l (e := e) (fun w ↦ by
    simpa only [ev,← funext_iff] using fib w)
  simpa only [ev] using dim

/-- An image-dimension bound can be inserted on the three normal
coordinates if additional radical equations cut out their values. -/
theorem normalFlag_singularOff_dimension [IsAlgClosed k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) {m : ℕ}
    (L : Vec k n →ₗ[k] Vec k m) (ker : L.ker = S) :
    affineDim (singularCone F \ (H : Set _)) ≤
      affineDim (L '' (singularCone F \ (H : Set _))) + finrank k A := by
  apply linearProjection_fibre_dimension _ (normalFlag_singularOff_constructible hom flag) L
  intro w
  apply fibreDimension_of_sub_mem
  rintro x ⟨hx,aw⟩ z ⟨hz,bw⟩
  apply normalFlag_singularDifference hom flag hz.1 hx.1 hz.2
  rw [← ker,LinearMap.mem_ker,map_sub,aw,bw,sub_self]

omit [NeZero (2:k)] in
/-- Removing a hyperplane from a maximal singular component that
meets its complement preserves the component's dimension. -/
theorem maximalSingularComponent_subset_of_offDimension [IsAlgClosed k] {F : Poly k n}
    {H : Submodule k (Vec k n)} {y : Vec k n} (hyper : (H : Set _) = {x | dot y x=0})
    {d t : ℕ} (dim : affineDim (singularCone F) = d) (smaller : t < d)
    (bound : affineDim (singularCone F \ (H : Set _)) ≤ t) :
    ∀ Z, maxSingularComponent F Z → Z ⊆ (H : Set _) := by
  let T := singularCone F \ (H : Set _)
  let D := linForm y
  have val (z : Vec k n) : eval z D = dot y z := by simp [D,linForm,dot]
  intro Z comp x hx
  by_contra out
  have outside : D ∉ vanishingIdeal k Z := fun h ↦
    out ((Set.ext_iff.mp hyper x).mpr ((val x).symm.trans (h x hx)))
  have openDense := vanishingIdeal_le_prime_of_open (vanishingIdeal k Z) comp.2.1 D outside T (by
    intro z hz unit
    have hz' := comp.1.1.le hz
    exact ⟨comp.2.2.1 hz',fun h ↦ unit ((val z).trans ((Set.ext_iff.mp hyper z).mp h))⟩)
  have bad := (ringKrullDim_le_of_surjective (Ideal.Quotient.factor openDense)
    (Ideal.Quotient.factor_surjective _)).trans bound
  change affineDim Z ≤ _ at bad
  rw [comp.2.2.2,dim] at bad
  exact (Nat.not_le_of_lt smaller) (by exact_mod_cast bad)

/-- For rank at least five, the off-hyperplane singular locus is too
small to contain an open piece of a maximal component in singular
codimension three, in any original vertex rank. -/
theorem normalFlag_maximalComponents_highRank [IsAlgClosed k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) (five : 5 ≤ R)
    {d : ℕ} (ambient : d+4=n) (dim : affineDim (singularCone F) = d) :
    ∀ Z, maxSingularComponent F Z → Z ⊆ (H : Set _) := by
  let b := finBasis k (Vec k n ⧸ S)
  let L := b.equivFun.toLinearMap.comp S.mkQ
  have ker : L.ker=S := by
    ext x
    change b.equivFun (S.mkQ x) = 0 ↔ x ∈ S
    rw [b.equivFun.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero S
  let T := singularCone F \ (H : Set _)
  have bound := (normalFlag_singularOff_dimension hom flag L ker).trans
    (add_le_add_left ((affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ _)) _)
  obtain ⟨_,_,_,y,Q,_,_,hyper,_,_,rank⟩ := flag
  have qr := S.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at qr
  exact maximalSingularComponent_subset_of_offDimension hyper dim
    (by omega : finrank k (Vec k n ⧸ S) + finrank k A < d) (by exact_mod_cast bound)

end DimensionGrowth
