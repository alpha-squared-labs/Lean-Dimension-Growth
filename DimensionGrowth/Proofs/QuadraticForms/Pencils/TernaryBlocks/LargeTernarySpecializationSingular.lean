/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOppositeRanks
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftCriticalFibre
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TangentCurveSections
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilMaximalSpace
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryLowRankFibres
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! The derivatives on the affine fibres of the ternary block presentation.
They detect the spanning quadric and give the two independent cuts on
a nonzero binary fibre of the singular locus. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [CharZero k] {m : ℕ}

/-- Every normal derivative, at any point of any affine fibre. -/
theorem largeTernary_normalDerivative {F : Poly k (m+3)} (M : Mat k m)
    (B : Fin m → Poly k 3) (c : Poly k 3)
    (form : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t)
    (x : Vec k m) (t : Vec k 3) (j : Fin 3) :
    eval (Fin.append x t) (pderiv (Fin.natAdd m j) F)=
      (if j=0 then quad M x else 0)+(jacobian B t).col j ⬝ᵥ x+eval t (pderiv j c) := by
  let a := Fin.append (fun i ↦ C (x i)) (X : Fin 3 → Poly k 3)
  have specialize (P : Poly k (m+3)) (s : Vec k 3) : eval s (aeval a P)=eval (Fin.append x s) P := by
    change aeval s (aeval a P)=aeval _ P
    rw [comp_aeval_apply]
    congr 2
    ext i
    cases i using Fin.addCases <;> simp [a]
  have eq : aeval a F=X (0:Fin 3)*C (quad M x)+∑ i,B i*C (x i)+c := by
    apply MvPolynomial.funext
    intro s
    rw [specialize,form]
    simp [quadricZeroCentreModel,quadricZeroCentreOutputs,dot]
  have deriv : pderiv j (aeval a F)=aeval a (pderiv (Fin.natAdd m j) F) := by
    rw [pderiv_aeval,Fin.sum_univ_add]
    simp [a,pderiv_X,Pi.single_apply,mul_ite]
  rw [←specialize,←deriv,eq]
  by_cases hj : j=0 <;> simp [pderiv_X,Matrix.col,jacobian,dotProduct,hj,Ne.symm,mul_comm]

/-- The first block of gradient coordinates on the same affine fibre. -/
theorem largeTernary_tangentialDerivative {F : Poly k (m+3)} (hom : F.IsHomogeneous 3) (M : Mat k m)
    (sym : M.IsSymm) (B : Fin m → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (form : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t)
    (x : Vec k m) (t : Vec k 3) (i : Fin m) :
    eval (Fin.append x t) (pderiv (Fin.castAdd 3 i) F)=quadricZeroCentreShift M B x t i := by
  let e := splitEndpointCoordinates k m 3
  have value z : eval z F=quadricZeroCentreModel M B (fun s ↦ eval s c) (e z).1 (e z).2 :=
    (congrArg (fun h ↦ eval h F) (e.symm_apply_apply z)).symm.trans (form _ _)
  have basis : e (Pi.single (Fin.castAdd 3 i) 1)=(Pi.single i 1,0) := by
    apply Prod.ext <;> funext j
    · change (Pi.single (Fin.castAdd 3 i) 1 : Vec k (m+3)) (Fin.castAdd 3 j)= (Pi.single i 1 : Vec k m) j
      simp [Pi.single_apply]
    · change (Pi.single (Fin.castAdd 3 i) 1 : Vec k (m+3)) (Fin.natAdd m j)=0
      simp [ne_of_gt (show Fin.castAdd 3 i < Fin.natAdd m j by change i.val < m+j.val; omega)]
  have atPoint : e (Fin.append x t)=(x,t) := e.apply_symm_apply (x,t)
  have row := largeTernary_tangentGradient hom e.toLinearMap M sym B bh c ch value
    (Pi.single (Fin.castAdd 3 i) 1) (congrArg Prod.snd basis) (Fin.append x t)
  simpa only [LinearEquiv.coe_toLinearMap,basis,atPoint,single_one_dotProduct,gradientAt] using row

/-- On the tangential subspace the singular scheme's point set is
precisely the zero locus of its transverse quadratic form. -/
theorem largeTernary_tangentSingular_iff {F : Poly k (m+3)} (hom : F.IsHomogeneous 3) (M : Mat k m)
    (sym : M.IsSymm) (B : Fin m → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (form : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t)
    (x : Vec k m) : Fin.append x 0∈singularCone F ↔ quad M x=0 := by
  have tail (j : Fin 3) : eval (Fin.append x 0) (pderiv (Fin.natAdd m j) F)=if j=0 then quad M x else 0 := by
    rw [largeTernary_normalDerivative M B c form]
    have bz (i) : eval 0 (pderiv j (B i))=0 := by
      simpa using (show (pderiv j (B i)).IsHomogeneous 1 from (bh i).pderiv).eval_smul (0:k) 0
    have cz : eval 0 (pderiv j c)=0 := by simpa using (show (pderiv j c).IsHomogeneous 2 from ch.pderiv).eval_smul (0:k) 0
    simp only [jacobian,Matrix.col,Matrix.transpose_apply,Matrix.of_apply,dotProduct,bz,zero_mul,Finset.sum_const_zero,cz,add_zero]
  have bz : quadricZeroCentreOutputs B 0=0 := by ext i; simpa [quadricZeroCentreOutputs] using (bh i).eval_smul (0:k) 0
  have cz : eval 0 c=0 := by simpa using ch.eval_smul (0:k) 0
  refine ⟨fun h ↦ (by simpa using (tail 0).symm.trans (h.2 _)),fun h ↦ ⟨?_,?_⟩⟩
  · rw [form,quadricZeroCentreModel,bz,cz]; simp [dot]
  · intro i
    cases i using Fin.addCases with
    | left j => rw [largeTernary_tangentialDerivative hom M sym B bh c ch form,quadricZeroCentreShift,bz]; simp
    | right j => simp only [tail,h,ite_self]

/-- For nonzero y the original tangential gradient determines x,
so even a nonempty affine singular fibre has dimension zero. -/
theorem largeTernary_singularOpen_fibre {F : Poly k (m+3)} (hom : F.IsHomogeneous 3) (M : Mat k m)
    (sym : M.IsSymm) (det : M.det≠0) (B : Fin m → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (form : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t)
    (t : Vec k 3) (nz : t 0≠0) : dimAtMost {x | Fin.append x t∈singularCone F} 0 := by
  apply dimAtMost_zero_of_finite
  apply Set.Subsingleton.finite
  intro x hx v hv
  have read (w : Vec k m) (sing : Fin.append w t∈singularCone F) :
      (2*t 0) • (M *ᵥ w) = -quadricZeroCentreOutputs B t := by
    apply eq_neg_of_add_eq_zero_left
    exact funext fun i ↦ (largeTernary_tangentialDerivative hom M sym B bh c ch form w t i).symm.trans (sing.2 _)
  have eq := smul_right_injective _ (mul_ne_zero (by norm_num : (2:k)≠0) nz) ((read x hx).trans (read v hv).symm)
  have back := congrArg (fun w ↦ M⁻¹ *ᵥ w) eq
  simpa only [mulVec_mulVec,M.nonsing_inv_mul det.isUnit,one_mulVec] using back

private theorem nonconstant_quadric_on_hyperplane (M : Mat k m) (sym : M.IsSymm) (det : M.det≠0)
    (hm : 3≤m) (L : Module.Dual k (Vec k m)) (live : L≠0) : ∃ u∈L.ker,quad M u≠0 := by
  by_contra! zero
  have bound := isotropicSpace_radical_dimension M sym L.ker zero
  have dim := L.finrank_ker_add_one_of_ne_zero live
  rw [finrank_fin_fun] at dim
  have inject : Function.Injective M.mulVecLin := fun x v h ↦ by
    have eq := congrArg (fun z ↦ M⁻¹ *ᵥ z) h
    simpa only [mulVecLin_apply,mulVec_mulVec,M.nonsing_inv_mul det.isUnit,one_mulVec] using eq
  rw [LinearMap.ker_eq_bot.mpr inject,inf_bot_eq,finrank_bot] at bound
  omega

/-- On every fixed nonzero binary parameter, a linear derivative gives
a hyperplane and the y derivative cuts it by a genuine quadratic. -/
theorem largeTernary_singularBinary_fibre [IsAlgClosed k] (hm : 3≤m) {F : Poly k (m+3)}
    (M : Mat k m) (sym : M.IsSymm) (det : M.det≠0) (B : Fin m → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (c : Poly k 3)
    (rank : 2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (form : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t)
    (s : Vec k 2) (ns : s≠0) :
    dimAtMost {x | Fin.append x (flagTailLift s)∈singularCone F} (m-2 : ℕ) := by
  let t := flagTailLift s
  let W := {x : Vec k m | Fin.append x t∈singularCone F}
  change dimAtMost W _
  rcases W.eq_empty_or_nonempty with empty | ⟨p,hp⟩
  · exact Or.inl empty
  have live := (largeTernary_binaryDifferential _ (fun i ↦ homogeneous_linearPullback _ (bh i)) rank).2 s ns
  obtain ⟨j,nj⟩ : ∃ j : Fin 2, (jacobian B t).col j.succ≠0 := by
    by_contra! none
    apply live
    change jacobian (quadricZeroCentreRestriction B) s=0
    rw [←restrictedBinaryJacobian]
    apply Matrix.ext
    intro i j
    exact congrFun (none j) i
  let a := (jacobian B t).col j.succ
  let L := dotProductEquiv k (Fin m) a
  have nonzero : L≠0 := (dotProductEquiv k (Fin m)).map_ne_zero_iff.mpr nj
  have size := L.finrank_ker_add_one_of_ne_zero nonzero
  rw [finrank_fin_fun] at size
  let b := (jacobian B t).col 0
  let c₀ := eval t (pderiv 0 c)
  let P := flagFrameQuadric M+linForm b+C c₀
  have val (x : Vec k m) : eval x P=quad M x+b ⬝ᵥ x+c₀ := by simp [P,flagFrameQuadric_eval,linForm,dotProduct]
  have cut (x : Vec k m) (hx : x∈W) : eval x P=0 := by
    rw [val]
    have d := largeTernary_normalDerivative M B c form x t 0
    exact (by simpa only [ite_true] using d.symm.trans (hx.2 _))
  have level (x : Vec k m) (hx : x∈W) : L x+eval t (pderiv j.succ c)=0 := by
    have d := largeTernary_normalDerivative M B c form x t j.succ
    change (jacobian B t).col j.succ ⬝ᵥ x+_=0
    exact (by simpa only [Fin.succ_ne_zero,ite_false,zero_add] using d.symm.trans (hx.2 _))
  have cap : finrank k L.ker≤(m-2)+1 := by omega
  refine affineFibre_properPolynomial (d:=m-2) W p L.ker cap ?_ P cut ?_
  · intro x hx
    change L (x-p)=0
    rw [map_sub,sub_eq_zero]
    exact add_right_cancel ((level x hx).trans (level p hp).symm)
  obtain ⟨u,hu,qu⟩ := nonconstant_quadric_on_hyperplane M sym det hm L nonzero
  by_contra! van
  have plus := van u hu
  have minus := van (-u) (L.ker.neg_mem hu)
  have atP := cut p hp
  rw [val] at plus minus atP
  change (p+u) ⬝ᵥ M *ᵥ (p+u)+b ⬝ᵥ (p+u)+c₀=0 at plus
  change (p+-u) ⬝ᵥ M *ᵥ (p+-u)+b ⬝ᵥ (p+-u)+c₀=0 at minus
  change p ⬝ᵥ M *ᵥ p+b ⬝ᵥ p+c₀=0 at atP
  simp only [mulVec_add,mulVec_neg,dotProduct_add,add_dotProduct,dotProduct_neg,neg_dotProduct] at plus minus
  apply qu
  change u ⬝ᵥ M *ᵥ u=0
  linear_combination (plus+minus-2*atP)/2

end DimensionGrowth
