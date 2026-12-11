/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic

/-! All prefixes of an ordered affine hyperplane flag can be placed in
graph coordinates simultaneously. A nonempty principal open in the
parameter space meets the chart where every leading minor is invertible.
Over an algebraic extension the chosen flag descends to one finite
extension. The final coordinate is never used as a pivot. -/
@[expose] public noncomputable section
open scoped BigOperators Classical
open MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag

/-- In a flag of `r` hyperplanes in dimension `r+1`, each row contains
an intercept followed by one coefficient for each coordinate. -/
abbrev Index (r : ℕ) := Fin r × Option (Fin (r+1))

variable {r : ℕ} {Ω : Type*} [Field Ω]

/-- The coefficient matrix in the first `t+1` rows and columns. -/
def pivot (x : Index r → Ω) (t : Fin r) : Matrix (Fin (t.val+1)) (Fin (t.val+1)) Ω :=
  fun i j ↦ x (i.castLE t.isLt, some (j.castLE (by omega)))

def pivotPolynomial (Ω : Type*) [Field Ω] (t : Fin r) : MvPolynomial (Index r) Ω :=
  Matrix.det (fun i j : Fin (t.val+1) ↦ X (i.castLE t.isLt, some (j.castLE (by omega))))

theorem eval_pivotPolynomial (x : Index r → Ω) (t : Fin r) :
    eval x (pivotPolynomial Ω t) = (pivot x t).det := by
  let A : Matrix (Fin (t.val+1)) (Fin (t.val+1)) (MvPolynomial (Index r) Ω) :=
    fun i j ↦ X (i.castLE t.isLt, some (j.castLE (by omega)))
  have h : A.map (eval x) = pivot x t := by
    ext i j
    exact eval_X _
  exact ((eval x).map_det A).trans (congrArg Matrix.det h)

private def diagonalPoint (i : Index r) : Ω :=
  match i.2 with
  | none => 0
  | some j => if i.1.val = j.val then 1 else 0

theorem pivotPolynomial_ne_zero (t : Fin r) : pivotPolynomial Ω t ≠ 0 := by
  intro h
  have e := congrArg (eval (diagonalPoint (r := r) (Ω := Ω))) h
  have D : pivot (diagonalPoint (r := r) (Ω := Ω)) t = 1 := by
    ext i j
    simp [pivot, diagonalPoint, Matrix.one_apply, Fin.ext_iff]
  simp [eval_pivotPolynomial,D] at e

/-- A single flag in a given nonempty parameter open has invertible
pivot blocks for every truncation. -/
theorem exists_regular_flag [Infinite Ω] (g : MvPolynomial (Index r) Ω) (hg : g ≠ 0) :
    ∃ x : Index r → Ω, eval x g ≠ 0 ∧ ∀ t, (pivot x t).det ≠ 0 := by
  classical
  let G := g * ∏ t : Fin r, pivotPolynomial Ω t
  have hn : G ≠ 0 := mul_ne_zero hg (Finset.prod_ne_zero_iff.mpr fun t _ ↦ pivotPolynomial_ne_zero t)
  have hex : ∃ x : Index r → Ω, eval x G ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.funext fun x ↦ by simp [h x])
  obtain ⟨x,hx⟩ := hex
  simpa [G, eval_pivotPolynomial, Finset.prod_ne_zero_iff] using (show ∃ y, eval y G ≠ 0 from ⟨x,hx⟩)

theorem map_pivot_det {E : Type*} [Field E] (f : E →+* Ω) (x : Index r → E) (t : Fin r) :
    f (pivot x t).det = (pivot (f ∘ x) t).det := f.map_det _

variable (k : Type*) [Field k] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]

/-- The intercepts and coefficients of every hyperplane of the flag
are simultaneously defined over one finite subextension. -/
theorem exists_regular_flag_finite_extension [Infinite Ω]
    (g : MvPolynomial (Index r) Ω) (hg : g ≠ 0) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧
      ∃ x : Index r → L, eval (fun i ↦ (x i : Ω)) g ≠ 0 ∧ ∀ t, (pivot x t).det ≠ 0 := by
  classical
  obtain ⟨y,hy,hpivot⟩ := exists_regular_flag g hg
  let L := IntermediateField.adjoin k (Set.range y)
  let x : Index r → L := fun i ↦ ⟨y i, IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  refine ⟨L, IntermediateField.finiteDimensional_adjoin fun a _ ↦
    (Algebra.IsAlgebraic.isAlgebraic a).isIntegral, x, hy, ?_⟩
  intro t h
  apply hpivot t
  let inc : L →+* Ω := algebraMap L Ω
  exact (map_pivot_det inc x t).symm.trans ((congrArg inc h).trans (map_zero inc))

def parameterPoint (x : Index r → Ω) : PrimeSpectrum (MvPolynomial (Index r) Ω) :=
  ⟨RingHom.ker (eval x), RingHom.ker_isPrime _⟩

/-- Every nonempty Zariski-open set of geometric flag parameters contains
a single regular flag defined over a finite intermediate extension. -/
theorem exists_regular_flag_in_open [Infinite Ω]
    (U : TopologicalSpace.Opens (PrimeSpectrum (MvPolynomial (Index r) Ω))) (hu : ∃ p, p ∈ U) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧
      ∃ x : Index r → L, parameterPoint (fun i ↦ (x i : Ω)) ∈ U ∧ ∀ t, (pivot x t).det ≠ 0 := by
  obtain ⟨p,hp⟩ := hu
  obtain ⟨_, ⟨g,rfl⟩, mem, sub⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    PrimeSpectrum.isBasis_basic_opens hp
  have nz : g ≠ 0 := fun eq ↦ (PrimeSpectrum.mem_basicOpen _ _).mp mem (eq ▸ p.asIdeal.zero_mem)
  obtain ⟨L, fd, x, good, piv⟩ := exists_regular_flag_finite_extension k g nz
  exact ⟨L, fd, x, sub ((PrimeSpectrum.mem_basicOpen _ _).mpr good), piv⟩

end DimensionGrowth.BettiPhaseGraph.GenericFlag
