/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionSeparation
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Integer

/-! A single geometric lift of the generic point gives equality of
function fields in characteristic zero. Clearing denominators in a finite
set of module generators gives a conductor in the projected algebra. -/

public noncomputable section
open MvPolynomial
open scoped nonZeroDivisors
namespace DimensionGrowth

/-- In characteristic zero the number of embeddings into an algebraically
closed overfield detects the degree of a finite extension. For a finite
birational inclusion of domains one denominator works for the whole ring. -/
theorem projection_conductor_of_unique_lift {k R E : Type*} [Field k] [CommRing R] [IsDomain R]
    [CharZero R] [Algebra k R] [Field E] [Algebra k E] [IsAlgClosed E]
    (B : Subalgebra k R) [Module.Finite B R] (base : R →ₐ[k] E) (inj : Function.Injective base)
    (unique : ∀ f : R →ₐ[k] E, (∀ b : B, f b = base b) → f = base) :
    ∃ b : B, b ≠ 0 ∧ ∀ r : R, b.val * r ∈ B := by
  classical
  let F := FractionRing B
  let L := FractionRing R
  let : Algebra F L := FractionRing.liftAlgebra B L
  let ι : L →+* E := IsFractionRing.lift inj
  have onR (r : R) : ι (algebraMap R L r) = base r := IsFractionRing.lift_algebraMap _ _
  let : Algebra F E := (ι.comp (algebraMap F L)).toAlgebra
  let embed : L →ₐ[F] E := { ι with commutes' := fun _ ↦ rfl }
  have commute (b : B) : algebraMap F L (algebraMap B F b) = algebraMap R L b.val :=
    (IsScalarTower.algebraMap_apply B F L b).symm.trans (IsScalarTower.algebraMap_apply B R L b)
  have all (τ : L →ₐ[F] E) : τ = embed := by
    have onB (b : B) : τ (algebraMap R L b.val) = base b := by
      rw [← commute,τ.commutes]
      change ι (algebraMap F L (algebraMap B F b)) = _
      rw [commute,onR]
    let f : R →ₐ[k] E := { τ.toRingHom.comp (algebraMap R L) with
      commutes' := fun a ↦ (onB (algebraMap k B a)).trans (base.commutes a) }
    have eq := unique f onB
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext R⁰
    exact RingHom.ext fun r ↦ (DFunLike.congr_fun eq r).trans (onR r).symm
  have rank : Module.finrank F L = 1 := by
    rw [← AlgHom.card F L E,Fintype.card_eq_one_iff]
    exact ⟨embed,all⟩
  have onto := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp rank).surjective
  obtain ⟨m,v,span⟩ := Module.Finite.exists_fin (R := B) (M := R)
  choose w hw using fun i : Fin m ↦ onto (algebraMap R L (v i))
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples B⁰ Finset.univ w
  refine ⟨b,nonZeroDivisors.ne_zero b.property,fun r ↦ ?_⟩
  have hr : r ∈ Submodule.span B (Set.range v) := span ▸ Submodule.mem_top
  induction hr using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨a,ha⟩ := hb i (Finset.mem_univ i)
    have val : algebraMap R L (a : R) = algebraMap R L ((b.val:R) * v i) := by
      rw [← commute,ha,Algebra.smul_def,map_mul,commute,hw,map_mul]
    exact (IsFractionRing.injective R L val) ▸ a.property
  | zero => simp
  | add x y _ _ hx hy => simpa only [mul_add] using B.add_mem hx hy
  | smul c x _ hx =>
    change (b.val:R) * ((c:R)*x) ∈ B
    rw [mul_left_comm]
    exact B.mul_mem c.property hx

@[expose] def projectionForms {k : Type*} [Field k] {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) : Poly k n := linForm fun j ↦ (A i j:k)

theorem projectionForms_hom {k : Type*} [Field k] {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) :
    (projectionForms (k := k) A i).IsHomogeneous 1 := (homogeneousSubmodule (Fin n) k 1).sum_mem
      fun j _ ↦ (isHomogeneous_X k j).C_mul _

theorem aeval_projectionForms {K E : Type*} [Field K] [Field E] [Algebra K E] {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (x : Vec E n) (i : Fin m) :
    aeval x (projectionForms (k := K) A i) = intMap A x i := by
  simp [projectionForms,linForm,intMap]

/-- The original embedded cone has a finite birational projection to
d+2 coordinates with integer entries bounded by its embedded degree.
Birationality is recorded by a nonzero conductor in its coordinate algebra. -/
theorem boundedBirationalProjection {K : Type*} [Field K] [CharZero K] {n d δ : ℕ}
    (I : Ideal (Poly K n)) (hi : IsProjectiveIdeal I) (geom : primeGeometric I)
    (deg : DimDegree I d δ) (pos : 0 < δ) :
    ∃ A : Matrix (Fin (d+2)) (Fin n) ℤ, (∀ i j, (A i j).natAbs ≤ δ) ∧
      let B := projectionAlgebra I (projectionForms A)
      Module.Finite B (Poly K n ⧸ I) ∧ ∃ b : B, b ≠ 0 ∧ ∀ r : Poly K n ⧸ I, b.val * r ∈ B := by
  let : I.IsPrime := hi.2.1
  let R := Poly K n ⧸ I
  let q := Ideal.Quotient.mkₐ K I
  let L := FractionRing R
  let E := Alg L
  let ι := (algebraMap L E).comp (algebraMap R L)
  let : Algebra K E := (ι.comp (algebraMap K R)).toAlgebra
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let : CharZero R := charZero_of_injective_algebraMap (algebraMap K R).injective
  let base : R →ₐ[K] E := { ι with commutes' := fun _ ↦ rfl }
  have inj : Function.Injective base := (algebraMap L E).injective.comp (IsFractionRing.injective R L)
  let pt (f : R →ₐ[K] E) (i : Fin n) := f (q (X i))
  have eq (f : R →ₐ[K] E) : aeval (R := K) (pt f) = f.comp q := by ext i; simp [pt]
  have lies (f : R →ₐ[K] E) : pt f ∈ zeroLocus E I := by
    intro g hg
    rw [eq,AlgHom.comp_apply,show q g = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hg,map_zero]
  have nz : pt base ≠ 0 := by
    obtain ⟨i,hi⟩ := hi.2.2
    intro h
    exact hi (Ideal.Quotient.eq_zero_iff_mem.mp (inj ((congrFun h i).trans base.map_zero.symm)))
  obtain ⟨A,small,centre,_,unique⟩ := boundedProjection_at_point I hi geom deg pos (pt base) (lies base) nz
  let Ls := projectionForms (k := K) A
  let B := projectionAlgebra I Ls
  have fin : Module.Finite B R := finite_of_projectionCentre (E := E) I hi.1 Ls (projectionForms_hom A)
    (fun x hx zeros ↦ centre x hx (funext fun i ↦ (aeval_projectionForms A x i (K := K)).symm.trans (zeros i)))
  let : Module.Finite B R := fin
  refine ⟨A,small,fin,projection_conductor_of_unique_lift B base inj ?_⟩
  intro f agree
  have same := unique (pt f) (lies f) (funext fun i ↦ by
    rw [← aeval_projectionForms (K := K),← aeval_projectionForms (K := K),eq,eq]
    exact agree ⟨q (Ls i),Algebra.subset_adjoin (Set.mem_range_self i)⟩)
  have on : f.comp q = base.comp q := (eq f).symm.trans ((congrArg (aeval (R := K)) same).trans (eq base))
  ext r
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective r
  exact DFunLike.congr_fun on g

end DimensionGrowth
