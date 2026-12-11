/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.LargeFibres
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Lower bounds for the Gauss fibre at a point of a contained linear
space. A list of homogeneous equations cuts the dimension through the
given point by at most its length, including improper intersections. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- Follow a projective component through a specified nonzero vector at
each cut. Earlier equations may already vanish on the chosen component. -/
theorem projectiveCuts_throughPoint {p : Vec k n} (np : p ≠ 0) (forms : List (Poly k n)) {r : ℕ}
    (hr : 0 < r) (hom : ∀ H ∈ forms, H.IsHomogeneous r) (van : ∀ H ∈ forms, eval p H = 0)
    (I : Ideal (Poly k n)) (hi : IsProjectiveIdeal I) {d δ : ℕ} (degree : DimDegree I d δ)
    (onI : p ∈ zeroLocus k I) :
    ∃ (P : Ideal (Poly k n)) (e m : ℕ), I ≤ P ∧ (∀ H ∈ forms, H ∈ P) ∧
      IsProjectiveIdeal P ∧ DimDegree P e m ∧ d ≤ e + forms.length ∧ p ∈ zeroLocus k P := by
  induction forms generalizing I d δ with
  | nil => exact ⟨I,d,δ,le_rfl,by simp,hi,degree,by simp,onI⟩
  | cons H tail ih =>
    have next : ∃ (J : Ideal (Poly k n)) (e m : ℕ), I ≤ J ∧ H ∈ J ∧ IsProjectiveIdeal J ∧
        DimDegree J e m ∧ d ≤ e+1 ∧ p ∈ zeroLocus k J := by
      by_cases inside : H ∈ I
      · exact ⟨I,d,δ,le_rfl,inside,hi,degree,Nat.le_succ d,onI⟩
      obtain ⟨l,_,props,cover⟩ := properSection_components I hi degree (hom _ List.mem_cons_self) inside hr
      obtain ⟨t,ht,onT⟩ := (cover p np).mp ((mem_zeroLocus_principalSection I H p).mpr ⟨onI,van _ List.mem_cons_self⟩)
      obtain ⟨minimal,prime,dim,_,deg⟩ := props t ht
      exact ⟨t.1,t.2.1,t.2.2,le_sup_left.trans minimal.le,
        minimal.le ((le_sup_right : Ideal.span {H} ≤ I ⊔ Ideal.span {H}) (Ideal.mem_span_singleton_self H)),
        prime,deg,dim.ge,onT⟩
    obtain ⟨J,e,m,sub,mem,prime,deg,drop,onJ⟩ := next
    obtain ⟨P,u,v,le,rest,pp,pd,small,onP⟩ := ih (fun G h ↦ hom G (List.mem_cons_of_mem _ h))
      (fun G h ↦ van G (List.mem_cons_of_mem _ h)) J prime deg onJ
    exact ⟨P,u,v,sub.trans le,fun G h ↦ (List.mem_cons.mp h).elim (fun eq ↦ eq ▸ le mem) (rest G),
      pp,pd,by simp only [List.length_cons]; omega,onP⟩

/-- The scaled gradient graph retains the original point as its second
coordinate. Its fibre over zero contains the entire original hypersurface. -/
def scaledGaussGraph (F : Poly k n) : Set (Vec k (n+n)) :=
  {z | let x := z ∘ Fin.natAdd n
       eval x F = 0 ∧ ∃ a : k, z ∘ Fin.castAdd n = a • gradientAt F x}

theorem mem_scaledGaussGraph (F : Poly k n) (y x : Vec k n) :
    Fin.append y x ∈ scaledGaussGraph F ↔ eval x F = 0 ∧ ∃ a : k, y = a • gradientAt F x := by
  have head : Fin.append y x ∘ Fin.castAdd n = y := funext fun i ↦ Fin.append_left ..
  have tail : Fin.append y x ∘ Fin.natAdd n = x := funext fun i ↦ Fin.append_right ..
  change (eval (Fin.append y x ∘ Fin.natAdd n) F = 0 ∧ ∃ a : k,
    Fin.append y x ∘ Fin.castAdd n = a • gradientAt F (Fin.append y x ∘ Fin.natAdd n)) ↔ _
  rw [head,tail]

/-- The gradient on a contained space takes its values in the annihilator
of that same space, including at singular points. -/
theorem gradientAt_mem_annihilator [Infinite k] {F : Poly k n} (U : Submodule k (Vec k n))
    (van : ∀ x ∈ U, eval x F = 0) {x : Vec k n} (hx : x ∈ U) :
    gradientAt F x ∈ coordinateAnnihilator U :=
  (mem_coordinateAnnihilator U _).mpr fun v hv ↦ (dotProduct_comm ..).trans
    ((eval_polar_eq_dot_gradient F v x).symm.trans (polar_vanishes_on_subspace van hv x hx))

/-- Inside a space with normal space N, a specified nonzero normal g
is singled out projectively by dim(N)-1 linear equations. Applied to the
gradient these give quadrics in the original point coordinates. -/
theorem containedSpace_gaussEquations [Infinite k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (U : Submodule k (Vec k n)) (van : ∀ x ∈ U, eval x F = 0) {p : Vec k n} (hp : p ∈ U)
    (smooth : gradientAt F p ≠ 0) :
    ∃ forms : List (Poly k n), forms.length + 1 = finrank k (coordinateAnnihilator U) ∧
      (∀ H ∈ forms, H.IsHomogeneous 2) ∧ ∀ x ∈ U,
        (∀ H ∈ forms, eval x H = 0) ↔ ∃ t : k, t • gradientAt F p = gradientAt F x := by
  classical
  let N := coordinateAnnihilator U
  have normal (x) (hx : x ∈ U) : gradientAt F x ∈ N := gradientAt_mem_annihilator U van hx
  let g : N := ⟨gradientAt F p,normal p hp⟩
  let W := k ∙ g
  have one : finrank k W = 1 := finrank_span_singleton (fun z : g = 0 ↦ smooth (congrArg Subtype.val z))
  let b := finBasis k (N ⧸ W)
  obtain ⟨h,inv⟩ := N.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr N.subtype_injective)
  let q := b.equivFun.toLinearMap.comp (W.mkQ.comp h)
  let l (i : Fin (finrank k (N ⧸ W))) := (LinearMap.proj i).comp q
  let H (i) := aeval (fun j ↦ pderiv j F) (functionalPolynomial (l i))
  have val (i) (v : Vec k n) : eval v (H i) = q (gradientAt F v) i := by
    change aeval (R := k) v (aeval _ _) = _
    rw [comp_aeval_apply,MvPolynomial.aeval_eq_eval]
    exact eval_functionalPolynomial _ _
  refine ⟨List.ofFn H,?_,?_,?_⟩
  · simpa only [List.length_ofFn,one] using W.finrank_quotient_add_finrank
  · intro P hP
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hP
    have quad (j : Fin n) : (pderiv j F).IsHomogeneous 2 := hom.pderiv
    simpa only [one_mul,mul_one] using (functionalPolynomial_hom (l i)).aeval _ quad
  intro x hx
  let v : N := ⟨gradientAt F x,normal x hx⟩
  have back : h (gradientAt F x) = v := DFunLike.congr_fun inv v
  have kernel : q (gradientAt F x) = 0 ↔ v ∈ W := by
    change b.equivFun (W.mkQ (h (gradientAt F x))) = 0 ↔ _
    rw [back,b.equivFun.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero W
  rw [List.forall_mem_ofFn_iff]
  simp only [val]
  rw [show (∀ i, q (gradientAt F x) i = 0) ↔ q (gradientAt F x) = 0 from ⟨funext,fun z i ↦ congrFun z i⟩,
    kernel,Submodule.mem_span_singleton]
  exact ⟨fun ⟨t,eq⟩ ↦ ⟨t,congrArg Subtype.val eq⟩,fun ⟨t,eq⟩ ↦ ⟨t,Subtype.ext eq⟩⟩

/-- Through every point on a projective space of dimension at least five
on a cubic sevenfold, each scaled normal is in the locus of vector fibres
of dimension at least four. The estimate also covers singular points. -/
theorem fiveSpace_largeGaussFibre [IsAlgClosed k] {F : Poly k 9} (hom : F.IsHomogeneous 3)
    (U : Submodule k (Vec k 9)) (rank : 6 ≤ finrank k U) (van : ∀ x ∈ U, eval x F = 0)
    {p : Vec k 9} (hp : p ∈ U) (a : k) :
    a • gradientAt F p ∈ largeFibreLocus (scaledGaussGraph F) 3 := by
  let S (y : Vec k 9) := {x | Fin.append y x ∈ scaledGaussGraph F}
  change ¬dimAtMost (S _) 3
  by_cases smooth : gradientAt F p = 0
  · rw [smooth,smul_zero]
    have sub : (U : Set (Vec k 9)) ⊆ S 0 := fun x hx ↦ (mem_scaledGaussGraph ..).mpr
      ⟨van x hx,0,(zero_smul k _).symm⟩
    intro small
    have h := affineDim_le_of_dimAtMost (dimAtMost_subset sub small)
    rw [subspace_affineDim] at h
    have : finrank k U ≤ 3 := by exact_mod_cast h
    omega
  have np : p ≠ 0 := by
    rintro rfl
    apply smooth
    funext i
    change eval 0 (pderiv i F) = 0
    rw [eval_zero]
    exact (show (pderiv i F).IsHomogeneous 2 from hom.pderiv).coeff_eq_zero (d := 0) (by simp)
  obtain ⟨forms,len,quadrics,cut⟩ := containedSpace_gaussEquations hom U van hp smooth
  have vforms := (cut p hp).mpr ⟨1,one_smul _ _⟩
  let d := finrank k U - 1
  have rU : finrank k U = d+1 := by dsimp [d]; omega
  let I := vanishingIdeal k (U : Set (Vec k 9))
  obtain ⟨prime,δ,_,deg⟩ := subspaceIdeal_dimension U rU
  obtain ⟨P,e,_,le,formsP,pp,pd,dim,onP⟩ := projectiveCuts_throughPoint np forms (by decide : 0 < 2)
    quadrics vforms I prime deg ((subspace_zeroLocus U).ge hp)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp smooth
  have openDense : vanishingIdeal k (S (a • gradientAt F p)) ≤ P :=
    vanishingIdeal_le_prime_of_open P pp.2.1 (pderiv j F) (fun h ↦ hj (onP _ h)) _ (by
      intro x hx nz
      have onU := (subspace_zeroLocus U).le (zeroLocus_anti_mono le hx)
      obtain ⟨t,eq⟩ := (cut x onU).mp (fun H hH ↦ hx H (formsP H hH))
      have nt : t ≠ 0 := fun z ↦ nz (by
        rw [z,zero_smul] at eq; exact (congrFun eq j).symm)
      exact (mem_scaledGaussGraph ..).mpr ⟨van x onU,a/t,by rw [← eq,smul_smul,div_mul_cancel₀ _ nt]⟩)
  intro small
  have lower := ringKrullDim_le_of_surjective (Ideal.Quotient.factor openDense)
    (Ideal.Quotient.factor_surjective openDense)
  have h := lower.trans (affineDim_le_of_dimAtMost small)
  rw [coneDimension_of_dimDegree _ pp pd] at h
  have upper : e+1 ≤ 3 := by exact_mod_cast h
  have orth := coordinateAnnihilator_rank U
  omega

end DimensionGrowth
