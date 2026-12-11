/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourOutputSurface
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Rational inverse on a dominant source plane. For a cubic or
quartic image the fourth graded piece of the image is large enough
that two copies cannot embed in the ternary nonics. For five plane
conics the quadratic span has codimension at most one, so a common
linear multiplier places any two linear forms in the quadratic span. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {f : ℕ}

private theorem ratio_of_large_hilbertPiece (Q : Fin f → Poly k 3) (quad : ∀ i,(Q i).IsHomogeneous 2)
    (large : 28≤hilbertFunction (RingHom.ker (aeval (R:=k) Q).toRingHom) 4)
    {L M : Poly k 3} (linL : L.IsHomogeneous 1) (linM : M.IsHomogeneous 1) (nL : L≠0) (nM : M≠0) :
    ∃ A B : Poly k f,A.IsHomogeneous 4 ∧ B.IsHomogeneous 4 ∧ aeval Q A≠0 ∧ aeval Q B≠0 ∧
      L*aeval Q A=M*aeval Q B := by
  let φ := aeval (R:=k) Q
  let U := (homogeneousSubmodule (Fin f) k 4).map φ.toLinearMap
  let T := homogeneousSubmodule (Fin 3) k 9
  let : Module.Finite k U := inferInstanceAs (Module.Finite k ((homogeneousSubmodule (Fin f) k 4).map φ.toLinearMap))
  have homogeneous (p : U) : p.val.IsHomogeneous 8 := by
    obtain ⟨A,hA,r⟩ := p.property
    exact r ▸ IsHomogeneous.aeval hA Q quad
  let D₀ : U×U →ₗ[k] Poly k 3 := ((LinearMap.mulLeft k L).comp U.subtype).comp (LinearMap.fst k U U) -
    ((LinearMap.mulLeft k M).comp U.subtype).comp (LinearMap.snd k U U)
  let D := D₀.codRestrict T (fun p ↦ (linL.mul (homogeneous p.1)).sub (linM.mul (homogeneous p.2)))
  have size : finrank k T=55 := by
    simp only [T,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,Fintype.card_fin,Nat.multichoose_eq]
    decide
  rw [polynomialOutput_gradedFinrank] at large
  change 28≤finrank k U at large
  have ker : D.ker≠⊥ := by
    intro z
    have bnd := LinearMap.finrank_le_finrank_of_injective (f:=D) (LinearMap.ker_eq_bot.mp z)
    change finrank k (U×U)≤finrank k T at bnd
    rw [finrank_prod,size] at bnd
    omega
  obtain ⟨p,hp,np⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ker
  have eq : L*p.1.val=M*p.2.val := sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp hp))
  have left : p.1.val≠0 := by
    intro z
    have right : p.2.val=0 := (mul_eq_zero.mp ((eq.symm.trans (by rw [z,mul_zero])))).resolve_left nM
    exact np (Prod.ext (Subtype.ext z) (Subtype.ext right))
  have right : p.2.val≠0 := fun z ↦ left ((mul_eq_zero.mp (eq.trans (by rw [z,mul_zero]))).resolve_left nL)
  obtain ⟨A,hA,eqA⟩ := p.1.property
  obtain ⟨B,hB,eqB⟩ := p.2.property
  exact ⟨A,B,hA,hB,eqA ▸ left,eqB ▸ right,by rwa [←eqA,←eqB] at eq⟩

/-- For a plane-conic map with cubic or quartic image, every ratio
of linear forms can be recovered using ratios of quartics on the target.
The identities and nonzero denominators hold in the source polynomial ring. -/
theorem fourTernary_largeDegree_planeRatios (Q : Fin 4 → Poly k 3) (quad : ∀ i,(Q i).IsHomogeneous 2)
    {P : Poly k 4} {d : ℕ} (hom : P.IsHomogeneous d) (nz : P≠0) (lo : 3≤d) (hi : d≤4)
    (ker : RingHom.ker (aeval (R:=k) Q).toRingHom=Ideal.span {P})
    {L M : Poly k 3} (linL : L.IsHomogeneous 1) (linM : M.IsHomogeneous 1) (nL : L≠0) (nM : M≠0) :
    ∃ A B : Poly k 4,A.IsHomogeneous 4 ∧ B.IsHomogeneous 4 ∧ aeval Q A≠0 ∧ aeval Q B≠0 ∧
      L*aeval Q A=M*aeval Q B := by
  apply ratio_of_large_hilbertPiece Q quad _ linL linM nL nM
  rw [ker]
  have h := hypersurface_hilbertFunction (N:=3) hom nz 4 hi
  change hilbertFunction (Ideal.span {P}) 4+(4-d+3).choose 3=35 at h
  have small : (4-d+3).choose 3≤4 := Nat.choose_le_choose 3 (show 4-d+3≤4 by omega)
  omega

/-- Five or more independent ternary quadrics recover the ratio of
any two nonzero source linear forms by a ratio of target linear forms. -/
theorem fiveTernary_planeRatios (Q : Fin f → Poly k 3) (quad : ∀ i,(Q i).IsHomogeneous 2)
    (ind : LinearIndependent k Q) (many : 5≤f) {L M : Poly k 3}
    (linL : L.IsHomogeneous 1) (linM : M.IsHomogeneous 1) (nL : L≠0) (nM : M≠0) :
    ∃ A B : Poly k f,A.IsHomogeneous 1 ∧ B.IsHomogeneous 1 ∧ aeval Q A≠0 ∧ aeval Q B≠0 ∧
      L*aeval Q A=M*aeval Q B := by
  let U := homogeneousSubmodule (Fin 3) k 1
  let T := homogeneousSubmodule (Fin 3) k 2
  let q (i : Fin f) : T := ⟨Q i,quad i⟩
  let W := Submodule.span k (Set.range q)
  have li : LinearIndependent k q := LinearIndependent.of_comp T.subtype ind
  have dim : finrank k W=f := (finrank_span_eq_card li).trans (Fintype.card_fin _)
  have three : finrank k U=3 := by simp only [U,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,Fintype.card_fin,Nat.multichoose_eq]; decide
  have six : finrank k T=6 := by simp only [T,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,Fintype.card_fin,Nat.multichoose_eq]; decide
  have quot := W.finrank_quotient_add_finrank
  rw [dim,six] at quot
  let mul (g : Poly k 3) (hg : g.IsHomogeneous 1) : U →ₗ[k] T :=
    ((LinearMap.mulLeft k g).comp U.subtype).codRestrict _ (fun p ↦ hg.mul p.property)
  let D := (W.mkQ.comp (mul L linL)).prod (W.mkQ.comp (mul M linM))
  have ker : D.ker≠⊥ := by
    intro z
    have b := LinearMap.finrank_le_finrank_of_injective (f:=D) (LinearMap.ker_eq_bot.mp z)
    change finrank k U≤finrank k ((T ⧸ W)×(T ⧸ W)) at b
    rw [three,finrank_prod] at b
    omega
  obtain ⟨p,hp,np⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ker
  have pair := LinearMap.mem_ker.mp hp
  have rep (t : T) (h : W.mkQ t=0) : ∃ A : Poly k f,A.IsHomogeneous 1 ∧ aeval Q A=t.val := by
    have mem : t∈Submodule.span k (Set.range q) := (Submodule.Quotient.mk_eq_zero W).mp h
    rw [←Fintype.range_linearCombination] at mem
    obtain ⟨v,hv⟩ := mem
    refine ⟨linForm v,?_,?_⟩
    · exact (homogeneousSubmodule (Fin f) k 1).sum_mem fun i _ ↦ (isHomogeneous_X k i).C_mul _
    simpa [linForm,Fintype.linearCombination_apply,smul_eq_C_mul,q] using congrArg Subtype.val hv
  obtain ⟨A,hA,eqA⟩ := rep _ (congrArg Prod.snd pair)
  obtain ⟨B,hB,eqB⟩ := rep _ (congrArg Prod.fst pair)
  change aeval Q A=M*p.val at eqA
  change aeval Q B=L*p.val at eqB
  have nz : p.val≠0 := fun z ↦ np (Subtype.ext z)
  exact ⟨A,B,hA,hB,eqA ▸ mul_ne_zero nM nz,eqB ▸ mul_ne_zero nL nz,by rw [eqA,eqB]; ring⟩

private theorem planeRatios_separate (Q : Fin f → Poly k 3) {t : ℕ}
    (ratios : ∀ i : Fin 3,∃ A B : Poly k f,A.IsHomogeneous t ∧ B.IsHomogeneous t ∧
      aeval Q A≠0 ∧ X i*aeval Q A=X 0*aeval Q B) :
    ∃ S : Poly k 3,S≠0 ∧ ∀ x y : Vec k 3,eval x S≠0 → eval y S≠0 →
      ∀ c : k,c≠0 → (fun i ↦ eval x (Q i))=c • (fun i ↦ eval y (Q i)) →
        ∃ b : k,b≠0 ∧ x=b • y := by
  classical
  choose A B hA hB nz recover using ratios
  let S := X (0 : Fin 3) * ∏ i,aeval Q (A i)
  have openSet (v : Vec k 3) (hv : eval v S≠0) : v 0≠0 ∧ ∀ i,eval v (aeval Q (A i))≠0 := by
    simpa only [S,map_mul,eval_X,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies] using hv
  refine ⟨S,mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ nz i),?_⟩
  intro x y hx hy c nc same
  have ox := openSet x hx
  have oy := openSet y hy
  have rescale (g : Poly k f) (hom : g.IsHomogeneous t) : eval x (aeval Q g)=c^t*eval y (aeval Q g) := by
    have comp (v : Vec k 3) : eval v (aeval Q g)=eval (fun i ↦ eval v (Q i)) g := by
      change aeval (R:=k) v (aeval Q g)=_
      rw [comp_aeval_apply,aeval_eq_eval]; rfl
    rw [comp,comp,same,hom.eval_smul]
  refine ⟨x 0/y 0,div_ne_zero ox.1 oy.1,funext fun i ↦ ?_⟩
  have xr := congrArg (eval x) (recover i)
  have yr := congrArg (eval y) (recover i)
  simp only [map_mul,eval_X] at xr yr
  rw [rescale _ (hA i),rescale _ (hB i)] at xr
  change x i=x 0/y 0*y i
  field_simp [oy.1]
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero t nc) (oy.2 i))
  linear_combination (y 0)*xr-(x 0)*c^t*yr

/-- Every dominant plane with independent restricted quadrics separates
projective points on a dense open once the four-output quadric case
has been excluded in the original source. -/
theorem quaternaryNormal_restrictedSeparation [CharZero k] (M : NormalForms k 4 f) (many : 4≤f)
    (E : Vec k 3 →ₗ[k] Vec k 4) (ind : LinearIndependent k (fun i ↦ linearPullback E (M.outputs i)))
    (transfer : ∀ P : Poly k f,aeval (fun i ↦ linearPullback E (M.outputs i)) P=0 ↔ aeval M.outputs P=0)
    (notQuad : ¬(f=4 ∧ ∃ P : Poly k f,P≠0 ∧ P.IsHomogeneous 2 ∧ aeval M.outputs P=0)) :
    ∃ S : Poly k 3,S≠0 ∧ ∀ x y : Vec k 3,eval x S≠0 → eval y S≠0 →
      ∀ c : k,c≠0 → M.mapValue (E x)=c • M.mapValue (E y) → ∃ b : k,b≠0 ∧ x=b • y := by
  let Q (i) := linearPullback E (M.outputs i)
  have quad (i) : (Q i).IsHomogeneous 2 := homogeneous_linearPullback E (M.quadratic i)
  have glue {t : ℕ} (ratios : ∀ i : Fin 3, ∃ A B : Poly k f,A.IsHomogeneous t ∧ B.IsHomogeneous t ∧
      aeval Q A≠0 ∧ X i*aeval Q A=X 0*aeval Q B) :
      ∃ S : Poly k 3,S≠0 ∧ ∀ x y : Vec k 3,eval x S≠0 → eval y S≠0 →
        ∀ c : k,c≠0 → M.mapValue (E x)=c • M.mapValue (E y) → ∃ b : k,b≠0 ∧ x=b • y := by
    have value (v : Vec k 3) : (fun i ↦ eval v (Q i))=M.mapValue (E v) :=
      funext fun i ↦ eval_linearPullback E v (M.outputs i)
    simpa only [value] using planeRatios_separate Q ratios
  by_cases five : 5≤f
  · apply glue (t:=1)
    intro i
    obtain ⟨A,B,hA,hB,nA,_,rel⟩ := fiveTernary_planeRatios Q quad ind five
      (isHomogeneous_X _ i) (isHomogeneous_X _ 0) (X_ne_zero _) (X_ne_zero _)
    exact ⟨A,B,hA,hB,nA,rel⟩
  have four : f=4 := by omega
  subst f
  obtain ⟨d,P,lo,hi,hom,irr,ker,_⟩ := fourTernary_imageSurfaceEquation Q quad ind
  by_cases two : d=2
  · subst d
    apply False.elim
    exact notQuad ⟨rfl,P,irr.ne_zero,hom,(transfer P).mp (show P∈RingHom.ker (aeval (R:=k) Q).toRingHom by
      rw [ker]; exact Ideal.subset_span (Set.mem_singleton _))⟩
  apply glue (t:=4)
  intro i
  obtain ⟨A,B,hA,hB,nA,_,rel⟩ := fourTernary_largeDegree_planeRatios Q quad hom irr.ne_zero (by omega) hi ker
    (isHomogeneous_X _ i) (isHomogeneous_X _ 0) (X_ne_zero _) (X_ne_zero _)
  exact ⟨A,B,hA,hB,nA,rel⟩

/-- A quaternary quadratic normal system of generic rank three either
has exactly four outputs satisfying a quadric equation, or a dominant
linear source plane with generically one-to-one projective map. The
nonempty open and the recovery of all original homogeneous ratios are
defined over the given characteristic-zero field. -/
theorem quaternaryNormal_planeSeparation [CharZero k] (M : NormalForms k 4 f)
    (many : 4≤f) (upper : ∀ y,(jacobian M.outputs y).rank≤3) :
    (f=4 ∧ ∃ P : Poly k f,P≠0 ∧ P.IsHomogeneous 2 ∧ aeval M.outputs P=0) ∨
      ∃ E : Vec k 3 →ₗ[k] Vec k 4, Function.Injective E ∧
        (∀ P : Poly k f, aeval (fun i ↦ linearPullback E (M.outputs i)) P=0 ↔ aeval M.outputs P=0) ∧
        ∃ S : Poly k 3,S≠0 ∧ ∀ x y : Vec k 3,eval x S≠0 → eval y S≠0 →
          ∀ c : k,c≠0 → M.mapValue (E x)=c • M.mapValue (E y) → ∃ b : k,b≠0 ∧ x=b • y := by
  by_cases quad : f=4 ∧ ∃ P : Poly k f,P≠0 ∧ P.IsHomogeneous 2 ∧ aeval M.outputs P=0
  · exact Or.inl quad
  obtain ⟨E,inj,ind,transfer⟩ := quaternaryNormal_dominantPlane M many upper
  exact Or.inr ⟨E,inj,transfer,quaternaryNormal_restrictedSeparation M many E ind transfer quad⟩

end DimensionGrowth
