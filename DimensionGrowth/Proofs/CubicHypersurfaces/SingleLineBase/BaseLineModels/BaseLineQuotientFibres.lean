/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixQuaternaryLineFibre
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixQuaternaryLineFibre
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry
import Mathlib.Algebra.MvPolynomial.Funext

/-! Every nonzero fibre of the six quaternary outputs in the base-line
model of `Claim.descendedSingularPlane` is at most one-dimensional. Before projection from the
output kernel, the seven quadrics determine each point outside the
base plane up to simultaneous sign. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- The complete seven-coordinate system separates sign orbits away
from its vector plane, in any characteristic. -/
theorem baseLineQuadraticValue_eq_iff (p x : Vec k 4) (off : p 0≠0 ∨ p 1≠0) :
    baseLineQuadraticValue x=baseLineQuadraticValue p ↔ x=p ∨ x= -p := by
  have scale (a : k) : baseLineQuadraticValue (a • p)=a^2 • baseLineQuadraticValue p := by
    funext i;fin_cases i <;> simp [baseLineQuadraticValue] <;> ring
  have nz : baseLineQuadraticValue p≠0 := fun zero ↦
    off.elim (· ((baseLineQuadraticValue_zero p).mp zero).1) (· ((baseLineQuadraticValue_zero p).mp zero).2)
  constructor
  · intro eq
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (baseLineValue_proportional p x off one_ne_zero (by simpa using eq))
    have one : a^2=1 := smul_left_injective k nz ((scale a).symm.trans (eq.trans (one_smul k _).symm))
    rcases sq_eq_one_iff.mp one with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · rfl
    · simpa using scale (-1)

private def baseLineQuadricPolynomials (k : Type) [Field k] : Fin 7 → Poly k 4 :=
  ![X 0^2,X 0*X 1,X 1^2,X 0*X 2,X 0*X 3,X 1*X 2,X 1*X 3]

private theorem baseLineQuadricPolynomials_eval (x : Vec k 4) (i : Fin 7) :
    eval x (baseLineQuadricPolynomials k i)=baseLineQuadraticValue x i := by
  fin_cases i <;> simp [baseLineQuadricPolynomials,baseLineQuadraticValue]

/-- In every adapted model, the fibre over a nonzero output maps with
at most two points per fibre to a translate of the one-dimensional
projection kernel. Its geometric dimension is at most one. -/
theorem baseLineQuotient_nonzeroFibre [IsAlgClosed k] (M : NormalForms k 4 6) (A : Vec k 7 →ₗ[k] Vec k 6)
    (one : finrank k A.ker=1) (output : ∀ x,M.mapValue x=A (baseLineQuadraticValue x)) (y : Vec k 6) (ny : y≠0) :
    dimAtMost (M.fiber y) 1 := by
  let Z := M.fiber y
  let C : Chart k 4 := ⟨List.ofFn (fun i : Fin 6 ↦ M.outputs i-MvPolynomial.C (y i)),[]⟩
  have chart : Z=C.carrier := by
    ext x
    change M.mapValue x=y ↔ x∈C.carrier
    constructor
    · intro eq
      refine ⟨?_,by simp [C]⟩
      intro Q hQ
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hQ
      simpa only [NormalForms.mapValue,map_sub,eval_C,sub_eq_zero] using (congrFun eq i : eval x (M.outputs i)=y i)
    · intro h
      funext i
      have van := h.1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
      simpa only [NormalForms.mapValue,map_sub,eval_C,sub_eq_zero] using van
  obtain ⟨b,bc⟩ := C.exists_bound
  have cx : complexity Z (4+b+1) := chart ▸ C.complexity_carrier bc
  let V := baseLineQuadricPolynomials k
  have small (z : Vec k 7) : dimAtMost {x | x∈Z ∧ ∀ i,eval x (V i)=z i} 0 := by
    let S := {x : Vec k 4 | x∈Z ∧ ∀ i,eval x (V i)=z i}
    rcases S.eq_empty_or_nonempty with empty | ⟨p,hp⟩
    · exact Or.inl empty
    have read (t : Vec k 4) (ht : t∈S) : baseLineQuadraticValue t=z :=
      funext fun i ↦ (baseLineQuadricPolynomials_eval t i).symm.trans (ht.2 i)
    have zero : baseLineQuadraticValue p≠0 := fun eq ↦ ny ((show M.mapValue p=y from hp.1).symm.trans
      ((output p).trans (by rw [eq,map_zero])))
    have off : p 0≠0 ∨ p 1≠0 := by
      by_contra! both
      exact zero ((baseLineQuadraticValue_zero p).mpr both)
    apply dimAtMost_zero_of_finite
    apply (Set.toFinite ({p,-p} : Set (Vec k 4))).subset
    intro x hx
    simpa using (baseLineQuadraticValue_eq_iff p x off).mp ((read x hx).trans (read p hp).symm)
  have dim := constructible_fibre_dimension Z ⟨_,cx⟩ V small
  have image : (fun x i ↦ eval x (V i)) '' Z ⊆ {z | A z=y} := by
    rintro _ ⟨x,hx,rfl⟩
    change A (fun i ↦ eval x (V i))=y
    rw [show (fun i ↦ eval x (V i))=baseLineQuadraticValue x from funext (baseLineQuadricPolynomials_eval x)]
    exact (output x).symm.trans hx
  have cap := affineLinearFibre_dimension A y
  rw [one] at cap
  apply dimAtMost_of_affineDim_le
  exact (by simpa only [Nat.cast_zero,add_zero] using dim : affineDim Z≤_).trans
    ((affineDim_mono image).trans (affineDim_le_of_dimAtMost cap))


/-- Transport both the quadratic outputs and the cubic remainder to
coordinates adapted to a geometric base line. -/
theorem sixQuaternary_infiniteBase_adapted [IsAlgClosed k] (M : NormalForms k 4 6) (inf : M.base.Infinite) :
    ∃ (T : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 →ₗ[k] Vec k 6) (N : NormalForms k 4 6),
      finrank k A.ker=1 ∧ (∀ x,N.mapValue x=A (baseLineQuadraticValue x)) ∧
      (∀ x,N.mapValue x=M.mapValue (T x)) ∧ ∀ x,eval x N.residual=eval (T x) M.residual := by
  obtain ⟨U,dim,base⟩ := sixQuaternary_infiniteBase_line M inf
  obtain ⟨T,A,_,one,_,out⟩ := sixQuaternary_baseLine_quotient M U dim base
  let f := linearPullback T.toLinearMap
  have inj : Function.Injective f := by
    intro x y eq
    apply MvPolynomial.funext
    intro z
    obtain ⟨w,rfl⟩ := T.surjective z
    exact (eval_linearPullback T.toLinearMap w x).symm.trans ((congrArg (eval w) eq).trans (eval_linearPullback _ w y))
  let N : NormalForms k 4 6 := ⟨fun i ↦ f (M.outputs i),fun i ↦ homogeneous_linearPullback _ (M.quadratic i),
    M.independent.map' f.toLinearMap (LinearMap.ker_eq_bot.mpr inj),f M.residual,homogeneous_linearPullback _ M.cubic⟩
  have vals (x : Vec k 4) : N.mapValue x=M.mapValue (T x) := funext fun i ↦ eval_linearPullback _ x (M.outputs i)
  exact ⟨T,A,N,one,fun x ↦ (vals x).trans (out x),vals,fun x ↦ eval_linearPullback _ x M.residual⟩

/-- A nonzero geometric fibre of six independent quaternary quadrics
with infinite projective base has dimension at most one, without
choosing any frame in the hypotheses. -/
theorem sixQuaternary_infiniteBase_nonzeroFibre [IsAlgClosed k] (M : NormalForms k 4 6)
    (inf : M.base.Infinite) (y : Vec k 6) (ny : y≠0) : dimAtMost (M.fiber y) 1 := by
  obtain ⟨T,A,N,one,output,values,_⟩ := sixQuaternary_infiniteBase_adapted M inf
  have size := baseLineQuotient_nonzeroFibre N A one output y ny
  have maps (x : Vec k 4) (hx : x∈M.fiber y) : T.symm x∈N.fiber y := by
    change N.mapValue (T.symm x)=y
    rw [values,T.apply_symm_apply]
    exact hx
  exact dimAtMost_of_affineDim_le _ ((linearImage_dimension_le (N.fiber y) (M.fiber y) T.symm.toLinearMap
    T.toLinearMap maps (fun x _ ↦ T.apply_symm_apply x)).trans (affineDim_le_of_dimAtMost size))

end DimensionGrowth
