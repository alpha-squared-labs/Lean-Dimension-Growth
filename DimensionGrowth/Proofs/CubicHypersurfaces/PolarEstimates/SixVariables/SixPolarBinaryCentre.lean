/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPair
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.NonzeroCentreLevels
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual

/-! The singular binary slice in the original ternary variables.
Restricting five ternary quadrics to the plane cut by the linear
factor gives a proper displacement condition. Away from it every
nonzero-centre singular fibre has dimension at most one. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel

variable {k : Type} [Field k] (M : SixPolarBinaryModel k)

def singularDomain (p : Vec k 3) (v : Vec k 5) (h w : Vec k 2) : Set (Vec k (3+2)) :=
  {z ∈ twoEndpointFiber M.ternary p v | M.coefficient p z=0 ∧ M.binaryFrequency h w p z=0}

/-- The eight original twists separate all points, including on the
zero-rank binary slice. -/
theorem singularDomain_injOn (p : Vec k 3) (v : Vec k 5) (h w : Vec k 2) :
    Set.InjOn (fun z : Vec k (3+2) ↦ ((back z 1) • M.ternary.mapValue (front z+p),front z))
      (M.singularDomain p v h w) :=
  (twoEndpointFiber_injOn M.ternary p v).mono (fun _ hz ↦ hz.1)

/-- All dependence on the eight twists is through the injective
endpoint coefficients. -/
theorem singularTwist_phase (p l : Vec k 3) (d : Vec k 5) (h : Vec k 2) (z : Vec k (3+2)) :
    M.constantPhase d h p l z=M.constantPhase 0 h p 0 z+
      dot d ((back z 1) • M.ternary.mapValue (front z+p))+dot l (front z) := by
  have zd {n : ℕ} (x : Vec k n) : dot 0 x=0 := zero_dotProduct x
  have scaled (u : k) (x : Vec k 5) : dot d (u • x)=u*dot d x := dotProduct_smul ..
  simp only [constantPhase,zd,scaled,zero_add,add_zero];ring

/-- Both original binary covector equations are retained in this
five-variable phase sum. -/
theorem zeroTransform_phaseSum [Fintype k] (ψ : AddChar k ℂ) (p l : Vec k 3) (v d : Vec k 5)
    (h w : Vec k 2) : M.zeroTransform ψ p l v d h w=(Fintype.card k:ℂ)^5*
      phaseSum ψ (M.singularDomain p v h w) (M.constantPhase d h p l) := by
  classical
  unfold zeroTransform phaseSum
  apply congrArg ((Fintype.card k:ℂ)^5*·)
  let S := twoEndpointFiber M.ternary p v
  let A := (Set.toFinite S).toFinset
  change (∑ z∈A,if M.coefficient p z=0 ∧ M.binaryFrequency h w p z=0 then _ else 0)=_
  rw [←Finset.sum_filter]
  symm
  rw [←Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext z
  simp [A,S,singularDomain];tauto

/-- A nonzero linear factor cuts the three-dimensional input to a
plane. Five quadrics restricted to this plane admit a linear relation,
which gives a nonzero quadratic polynomial on the full input. -/
theorem displacementSeparator (active : M.factor≠0) :
    ∃ (φ : Vec k 5 →ₗ[k] k) (P : Poly k 3), P≠0 ∧ P.IsHomogeneous 2 ∧
      (∀ x,eval x P=φ (M.ternary.mapValue x)) ∧ (∀ x,M.factor x=0 → φ (M.ternary.mapValue x)=0) := by
  classical
  let U := M.factor.ker
  have two : finrank k U=2 := by
    have e := Module.Dual.finrank_ker_add_one_of_ne_zero active
    rw [finrank_fin_fun] at e
    change finrank k U+1=3 at e
    omega
  let c := (finBasis k U).equivFun
  let L := U.subtype.comp c.symm.toLinearMap
  let W := homogeneousSubmodule (Fin (finrank k U)) k 2
  let forms (i : Fin 5) : W := ⟨linearPullback L (M.ternary.outputs i),homogeneous_linearPullback L (M.ternary.quadratic i)⟩
  let T := Fintype.linearCombination k forms
  have wd : finrank k W=3 := by
    rw [show W=homogeneousSubmodule (Fin (finrank k U)) k 2 from rfl,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
      Fintype.card_fin,two,Nat.multichoose_eq];decide
  have small : T.ker≠⊥ := by
    intro bot
    have bad := LinearMap.finrank_le_finrank_of_injective (f:=T) (LinearMap.ker_eq_bot.mp bot)
    rw [finrank_fin_fun,wd] at bad;omega
  obtain ⟨a,rel,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot small
  let P := ∑ i,a i • M.ternary.outputs i
  let φ := dotProductEquiv k (Fin 5) a
  have val (x) : eval x P=φ (M.ternary.mapValue x) := by
    change eval x P=a ⬝ᵥ M.ternary.mapValue x
    simp [P,dotProduct,NormalForms.mapValue,Algebra.smul_def]
  refine ⟨φ,P,fun eq ↦ ne (funext (Fintype.linearIndependent_iff.mp M.ternary.independent a eq)),
    (homogeneousSubmodule (Fin 3) k 2).sum_mem (fun i _ ↦ (homogeneousSubmodule (Fin 3) k 2).smul_mem _ (M.ternary.quadratic i)),
    val,?_⟩
  intro x hx
  let t := c ⟨x,hx⟩
  have recover : L t=x := congrArg Subtype.val (c.symm_apply_apply ⟨x,hx⟩)
  have eq := congrArg (fun A : W ↦ eval t A.val) (show T a=0 from rel)
  change a ⬝ᵥ M.ternary.mapValue x=0
  simpa [T,Fintype.linearCombination_apply,forms,Algebra.smul_def,eval_linearPullback,recover,dotProduct,
    NormalForms.mapValue] using eq

/-- Outside the displacement quadric, the surviving nonzero-centre
stratum of the actual zero-rank fibre has dimension at most one.
The two scalars are confined to one proper plane curve. -/
theorem singularNonzeroCentre_dimension [IsAlgClosed k] (active : M.factor≠0) :
    ∃ P : Poly k 3, P≠0 ∧ P.IsHomogeneous 2 ∧ ∀ (p : Vec k 3) (v : Vec k 5) (h w : Vec k 2),
      eval p P≠0 → dimAtMost (M.singularDomain p v h w ∩ nonzeroCentreEndpointFiber M.ternary p v) 1 := by
  obtain ⟨φ,P,nz,hom,val,van⟩ := M.displacementSeparator active
  refine ⟨P,nz,hom,?_⟩
  intro p v h w out
  let N := M.ternary
  let G : Poly k 2 := (X 0+X 1)*C (φ v)+X 0*X 1*C (φ (N.mapValue p))
  have proper : G≠0 := by
    intro zero
    have test := congrArg (eval (![1,-1]:Vec k 2)) zero
    have ny : φ (N.mapValue p)≠0 := (val p) ▸ out
    simp [G,ny] at test
  let A : Chart k 2 := ⟨[G],[]⟩
  have dimA : dimAtMost A.carrier (1:ℕ) := by
    simpa [A,Chart.carrier] using hypersurface_dimAtMost (F:=G) (d:=1) proper
  let W (j : Fin 5) := (centreLevelChart N p v j).meet (A.pullCoordinates (Fin.natAdd 3))
  have sizes (j) : dimAtMost (W j).carrier (1:ℕ) := by
    apply endpointCentre_cut_dimension (d:=1) (e:=0) N p v j A dimA
    intro a _ live
    exact dimAtMost_zero_of_finite (fiveTernary_nonzeroFibre N (by decide) _ (fun z ↦ live (congrFun z j))).1
  apply dimAtMost_subset _ (dimAtMost_iUnion_fin _ sizes)
  rintro z ⟨hz,nonzero⟩
  obtain ⟨j,chart⟩ := nonzeroCentre_mem_chart N p v nonzero
  let b := back z 0
  let r := back z 1
  let centre := (b+r) • front z+r • p
  have killed : M.factor centre=0 := by
    have zero := hz.2.1
    change b*M.factor (front z)+r*M.factor (front z+p)=0 at zero
    rw [map_add] at zero
    change M.factor ((b+r) • front z+r • p)=0
    rw [map_add,map_smul,map_smul]
    change (b+r)*M.factor (front z)+r*M.factor p=0
    linear_combination zero
  have output := van centre killed
  have lev : N.mapValue centre= -((b+r) • v+(b*r) • N.mapValue p) := twoEndpoint_clearedCentre N p v hz.1
  change φ (N.mapValue centre)=0 at output
  rw [lev,map_neg,map_add,map_smul,map_smul,neg_eq_zero] at output
  have member : (back z : Vec k 2)∈A.carrier := by
    simpa [A,Chart.carrier,G,smul_eq_mul,b,r] using output
  exact Set.mem_iUnion.mpr ⟨j,(Chart.meet_mem ..).mpr ⟨chart,(A.pullCoordinates_mem _ _).mpr member⟩⟩

end DimensionGrowth.SixPolarBinaryModel
