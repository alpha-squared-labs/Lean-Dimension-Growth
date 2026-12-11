/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeProjectionNormals
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import all DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface

/-! Lifting linear subspaces from the closed image by inner projection.
Two independent normal denominators on the subspace force the inverse
quadratic fractions to be a single linear form in its coordinates. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] {n d c m : ℕ}

/-- Compatible quadratic numerators over linear denominators are
multiples of one linear form if two denominators are independent. -/
theorem compatibleQuadricFractions_linear {ι : Type} (A : ι → Module.Dual k (Vec k m))
    (B : ι → Poly k m) (hom : ∀ i,(B i).IsHomogeneous 2)
    (cross : ∀ i j,B i*functionalPolynomial (A j)=B j*functionalPolynomial (A i))
    (i j : ι) (u v : Vec k m) (unit : A i u≠0) (van : A i v=0) (second : A j v≠0) :
    ∃ l : Module.Dual k (Vec k m),∀ h, B h=functionalPolynomial (A h)*functionalPolynomial l := by
  let L := functionalPolynomial (A i)
  have nz : L≠0 := fun e ↦ unit ((eval_functionalPolynomial ..).symm.trans (by change eval u L=0;rw [e,map_zero]))
  have lin : L.IsHomogeneous 1 := functionalPolynomial_hom _
  have irreducible := irreducible_of_totalDegree_eq_one (lin.totalDegree nz) (by
    intro a h
    apply isUnit_iff_ne_zero.mpr
    rintro rfl
    exact nz (MvPolynomial.ext L 0 fun s ↦ by simpa using h s))
  have cop : ¬L∣functionalPolynomial (A j) := by
    rintro ⟨P,hP⟩
    apply second
    rw [←eval_functionalPolynomial,hP,map_mul,show eval v L=0 from (eval_functionalPolynomial ..).trans van,zero_mul]
  have divides : L∣B i*functionalPolynomial (A j) := (cross i j).symm ▸ dvd_mul_left L (B j)
  obtain ⟨Q,fac⟩ := (irreducible.prime.dvd_or_dvd divides).resolve_right cop
  let P := homogeneousComponent 1 Q
  have degP : P.IsHomogeneous 1 := homogeneousComponent_mem 1 Q
  have factor : B i=L*P := by
    have h := congrArg (homogeneousComponent 2) (fac.trans (mul_comm L Q))
    rw [homogeneousComponent_eq_self (hom i),component_mul_form lin] at h
    simpa only [P,ite_eq_left (by decide : 1≤2),Nat.reduceSub,mul_comm L] using h
  obtain ⟨a,eq⟩ := homogeneous_one degP
  let l := dotProductEquiv k (Fin m) a
  have poly : functionalPolynomial l=P := by
    rw [eq]
    change linForm (fun i ↦ l (Pi.single i 1))=linForm a
    apply congrArg linForm
    funext i
    simp [l,dotProductEquiv,dotProduct,Pi.single_apply]
  refine ⟨l,?_⟩
  intro h
  rw [poly]
  apply mul_right_cancel₀ nz
  calc
    B h*L=B i*functionalPolynomial (A h) := cross h i
    _ = _ := by rw [factor];ring

variable [IsAlgClosed k] [CharZero k]

/-- A linear subspace of the projected image meeting the projected
tangent space in codimension at least two has a unique linear lift
contained in the original variety and transverse to the centre. -/
theorem minimalDegree_linearLift {S : Set (Vec k (n+1))} (cl : closedCone S)
    (pr : (vanishingIdeal k S).IsPrime) (sp : Submodule.span k S=⊤) (deg : coneDegree S d (c+2))
    (size : d+c+1=n) (p : Vec k (n+1)) (on : p∈S) (nonvertex : ∃ x∈S,∃ a : k,x+a • p∉S)
    (T : Vec k (n+1) →ₗ[k] Vec k n) (onto : Function.Surjective T) (ker : T.ker=k ∙ p)
    (E : Vec k m →ₗ[k] Vec k n) (inside : ∀ x,E x∈zeroLocus k (vanishingIdeal k (T '' S)))
    (transverse : finrank k (((curveConeTangent (vanishingIdeal k S) p).map T).comap E)+2≤m) :
    ∃! G : Vec k m →ₗ[k] Vec k (n+1),T.comp G=E ∧ ∀ x,G x∈S := by
  let W := (curveConeTangent (vanishingIdeal k S) p).map T
  let V := W.comap E
  obtain ⟨R,sec⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (y) : T (R y)=y := DFunLike.congr_fun sec y
  let N := innerProjectionNormal S p R
  let A (q : coneQuadrics S) := (N q).comp E
  let B (q : coneQuadrics S) := -linearPullback E (linearPullback R q.val)
  have rangeEq : N.range=W.dualAnnihilator := minimalDegree_innerProjection_normalRange cl pr sp deg size p on nonvertex T R split ker
  have separate (x) (out : x∉V) : ∃ q : coneQuadrics S,A q x≠0 := by
    by_contra! van
    apply out
    change E x∈W
    rw [←Subspace.dualAnnihilator_dualCoannihilator_eq (W:=W),←rangeEq,Submodule.mem_dualCoannihilator]
    rintro _ ⟨q,rfl⟩
    exact van q
  have low : finrank k V+2≤m := transverse
  obtain ⟨u,nu⟩ : ∃ u,u∉V := by
    by_contra! all
    have eq : V=⊤ := top_unique (fun u _ ↦ all u)
    rw [eq,finrank_top,finrank_fin_fun] at low
    omega
  obtain ⟨q,unit⟩ := separate u nu
  have rank := Dual.finrank_ker_add_one_of_ne_zero (show A q≠0 from fun e ↦ unit (e ▸ rfl))
  rw [finrank_fin_fun] at rank
  obtain ⟨v,hv,nv⟩ : ∃ v∈(A q).ker,v∉V := by
    by_contra! sub
    have h := Submodule.finrank_mono (show (A q).ker≤V from sub)
    omega
  obtain ⟨r,second⟩ := separate v nv
  have cross (i j) : B i*functionalPolynomial (A j)=B j*functionalPolynomial (A i) := by
    apply MvPolynomial.funext
    intro x
    simp only [B,map_mul,map_neg,eval_linearPullback,eval_functionalPolynomial,neg_mul]
    exact congrArg Neg.neg (by simpa only [eval_linearPullback,A,N,LinearMap.comp_apply] using
      innerProjectionNormal_cross p on T R split ker i j (inside x))
  obtain ⟨l,factor⟩ := compatibleQuadricFractions_linear A B
    (fun i ↦ (homogeneous_linearPullback E (homogeneous_linearPullback R i.property.1)).neg) cross q r u v unit hv second
  let G := R.comp E+l.smulRight p
  have formula (x) : G x=R (E x)+l x • p := rfl
  have tp : T p=0 := LinearMap.mem_ker.mp (ker ▸ Submodule.mem_span_singleton_self p)
  have inverse (x) : T (G x)=E x := by rw [formula,map_add,map_smul,split,tp,smul_zero,add_zero]
  have contained (x) : G x∈S := by
    apply (minimalDegree_quadricLocus cl pr sp deg (by omega) _).mpr
    intro i
    have eq := congrArg (eval x) (factor i)
    simp only [B,map_neg,eval_linearPullback,map_mul,eval_functionalPolynomial] at eq
    rw [formula,innerProjectionNormal_graph p on R i,eval_linearPullback]
    change eval (R (E x)) i.val+l x*A i x=0
    linear_combination -eq
  refine ⟨G,⟨LinearMap.ext inverse,contained⟩,?_⟩
  rintro H ⟨invH,inH⟩
  have same (x) (out : x∉V) : H x=G x := by
    obtain ⟨z,_,unique⟩ := (minimalDegree_innerProjection_fibre_at cl pr sp deg size p on nonvertex
      T onto ker (E x) (inside x)).1 out
    exact (unique _ ⟨inH x,DFunLike.congr_fun invH x⟩).trans (unique _ ⟨contained x,inverse x⟩).symm
  apply LinearMap.ext
  intro x
  by_cases out : x∈V
  · have sum : x+u∉V := fun h ↦ nu (by simpa only [add_sub_cancel_left] using V.sub_mem h out)
    have eq := same (x+u) sum
    rw [map_add,map_add,same u nu] at eq
    exact add_right_cancel eq
  exact same x out

end DimensionGrowth
