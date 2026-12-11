/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannChartHeights
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Original Plücker coordinates for the three-spaces in the sevenfold count with large Gauss
image. On a pivot chart the matrix entries can be recovered by a fixed coordinate selection,
including at geometric points of the closure where an open incidence condition can fail. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

abbrev ThreeSpacePivot := Fin 4 ⊕ Fin 5 ≃ Fin 9

variable {k : Type} [Field k]

def threeSpaceMinorVector (e : ThreeSpacePivot) (W : Vec k 20) : Vec k 6561 :=
  grassmannChartMinors e W ∘ (finFunctionFinEquiv : (Fin 4 → Fin 9) ≃ Fin 6561).symm

def threeSpaceEntryIndex (e : ThreeSpacePivot) (j : Fin 21) : Fin 6561 :=
  finFunctionFinEquiv (grassmannChartEntryColumns e j)

theorem threeSpaceMinorVector_entries (e : ThreeSpacePivot) (W : Vec k 20) :
    threeSpaceMinorVector e W ∘ threeSpaceEntryIndex e = Fin.cons 1 W := by
  funext j
  simpa only [threeSpaceMinorVector, threeSpaceEntryIndex, Function.comp_apply, Equiv.symm_apply_apply]
    using congrFun (grassmannChartMinor_entries e W) j

@[simp] theorem threeSpaceMinorVector_pivot (e : ThreeSpacePivot) (W : Vec k 20) :
    threeSpaceMinorVector e W (threeSpaceEntryIndex e 0) = 1 :=
  congrFun (threeSpaceMinorVector_entries e W) 0

theorem threeSpaceMinorVector_ne_zero (e : ThreeSpacePivot) (W : Vec k 20) :
    threeSpaceMinorVector e W ≠ 0 := fun eq ↦ one_ne_zero
      ((threeSpaceMinorVector_pivot e W).symm.trans (congrFun eq _))

theorem threeSpaceMinorVector_extend {E : Type} [Field E] (ι : k →+* E)
    (e : ThreeSpacePivot) (W : Vec k 20) :
    threeSpaceMinorVector e (extendVec ι W) = extendVec ι (threeSpaceMinorVector e W) := by
  let A := Matrix.of fun (i : Fin 4) (l : Fin 9) ↦
    Sum.elim ((1 : Matrix (Fin 4) (Fin 4) k) i) ((entryMatrix W) i) (e.symm l)
  funext j
  change _ = ι (rowMinor A (finFunctionFinEquiv.symm j))
  rw [← rowMinor_map]
  apply congrArg (fun M : Matrix (Fin 4) (Fin 9) E ↦ rowMinor M (finFunctionFinEquiv.symm j))
  ext i l
  cases eq : e.symm l <;> simp [A, eq, Matrix.one_apply, apply_ite ι, entryMatrix, extendVec]

def threeSpaceMinorPoint (e : ThreeSpacePivot) (W : Vec k 20) : Point k 6561 :=
  Projectivization.mk k _ (threeSpaceMinorVector_ne_zero e W)

theorem threeSpaceMinorPoint_injective (e : ThreeSpacePivot) :
    Function.Injective (threeSpaceMinorPoint (k := k) e) := by
  intro W V eq
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp eq
  have one : a = 1 := by simpa only [Pi.smul_apply, smul_eq_mul, threeSpaceMinorVector_pivot,
    mul_one] using congrFun ha (threeSpaceEntryIndex e 0)
  rw [one, one_smul] at ha
  have same := congrArg (fun z : Vec k 6561 ↦ z ∘ threeSpaceEntryIndex e) ha
  rw [threeSpaceMinorVector_entries, threeSpaceMinorVector_entries] at same
  exact funext fun j ↦ (congrFun same j.succ).symm

theorem threeSpaceMinorPoint_height (K : Type) [Field K] [NumberField K]
    (e : ThreeSpacePivot) (W : Vec K 20) :
    (threeSpaceMinorPoint e W).mulHeight = planeHeight (LinearMap.range (chartSectionMap e W)) := by
  rw [threeSpaceMinorPoint, Projectivization.mulHeight_mk, threeSpaceMinorVector,
    Height.mulHeight_comp_equiv, grassmannChartMinor_height]

def threeSpaceMinorCone (e : ThreeSpacePivot) (S : Set (Vec k 20)) : Set (Vec k 6561) :=
  {z | ∃ W ∈ S, ∃ a : k, a • threeSpaceMinorVector e W = z}

private def scaledMinor (e : ThreeSpacePivot) (j : Fin 6561) : Poly k (20+1) :=
  let c : Fin 4 → Fin 9 := finFunctionFinEquiv.symm j
  let frame : Matrix (Fin 4) (Fin 9) (Poly k (20+1)) := Matrix.of fun i h ↦
    Sum.elim (fun l ↦ C ((1 : Matrix (Fin 4) (Fin 4) k) i l))
      (fun l ↦ X ((finProdFinEquiv (i,l)).castAdd 1)) (e.symm h)
  X ((0 : Fin 1).natAdd 20) * (frame.submatrix id c).det

private theorem scaledMinor_value (e : ThreeSpacePivot) (W : Vec k 20) (a : Vec k 1) (j : Fin 6561) :
    eval (Fin.append W a) (scaledMinor e j) = a 0 * threeSpaceMinorVector e W j := by
  rw [scaledMinor, map_mul, eval_X, Fin.append_right, RingHom.map_det]
  congr 1
  apply congrArg Matrix.det
  ext i l
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
  cases e.symm (finFunctionFinEquiv.symm j l) <;> simp [entryMatrix]

theorem threeSpaceMinorVector_polynomial (e : ThreeSpacePivot) :
    ∃ f : Fin 6561 → Poly k 20, ∀ W j, eval W (f j) = threeSpaceMinorVector e W j := by
  let v : Fin (20+1) → Poly k 20 := Fin.append (fun i ↦ X i) (fun _ ↦ 1)
  refine ⟨fun j ↦ aeval v (scaledMinor (k := k) e j), fun W j ↦ ?_⟩
  change aeval (R := k) W (aeval v (scaledMinor e j)) = _
  rw [comp_aeval_apply]
  have coords : (fun i ↦ aeval W (v i)) = Fin.append W (fun _ : Fin 1 ↦ 1) := by
    funext i
    cases i using Fin.addCases <;> simp [v, -Fin.natAdd_eq_addNat]
  rw [coords, MvPolynomial.aeval_eq_eval, scaledMinor_value, one_mul]

/-- Every polynomial identity in the chart matrices persists on the normalized
pivot slice of the projective closure, with the entries read in their original order. -/
theorem threeSpaceMinorClosure_test (e : ThreeSpacePivot) (S : Set (Vec k 20))
    {z : Vec k 6561} (closed : z ∈ zeroLocus k (vanishingIdeal k (threeSpaceMinorCone e S)))
    (unit : z (threeSpaceEntryIndex e 0) = 1) (f : Poly k 6561)
    (test : ∀ W ∈ S, eval (threeSpaceMinorVector e W) f = 0) : eval z f = 0 := by
  obtain ⟨g,hom,value⟩ := homogeneous_test_on_pivot (threeSpaceEntryIndex e 0) f
  have van : g ∈ vanishingIdeal k (threeSpaceMinorCone e S) := by
    rintro _ ⟨W,hw,a,rfl⟩
    change eval (a • threeSpaceMinorVector e W) g = 0
    rw [hom.eval_smul, value _ (threeSpaceMinorVector_pivot e W), test W hw, mul_zero]
  exact (value z unit).symm.trans (closed g van)

theorem threeSpaceMinorClosure_realized (e : ThreeSpacePivot) (S : Set (Vec k 20))
    {z : Vec k 6561} (closed : z ∈ zeroLocus k (vanishingIdeal k (threeSpaceMinorCone e S)))
    (unit : z (threeSpaceEntryIndex e 0) = 1) :
    threeSpaceMinorVector e (fun j ↦ z (threeSpaceEntryIndex e j.succ)) = z := by
  obtain ⟨f,coords⟩ := threeSpaceMinorVector_polynomial (k := k) e
  let entry (j : Fin 20) := threeSpaceEntryIndex e j.succ
  have recover (W : Vec k 20) : threeSpaceMinorVector e W ∘ entry = W :=
    funext fun j ↦ congrFun (threeSpaceMinorVector_entries e W) j.succ
  funext j
  change threeSpaceMinorVector e (z ∘ entry) j = z j
  have eq := threeSpaceMinorClosure_test e S closed unit (rename entry (f j) - X j) (fun W _ ↦ by
    simp only [map_sub, eval_rename, eval_X, recover, coords, sub_self])
  simpa only [map_sub, eval_rename, eval_X, coords, sub_eq_zero] using eq

/-- The projective degree budget depends only on the complexity of the
affine chart. Lower-dimensional pieces are retained and each piece meets the pivot. -/
theorem threeSpaceMinorCone_degreeCover (b : ℕ) : ∃ M, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (e : ThreeSpacePivot) (S : Set (Vec k 20)), complexity S b → dimAtMost S 4 →
    let I := vanishingIdeal k (threeSpaceMinorCone e S)
    ∃ l : List (Ideal (Poly k 6561) × ℕ × ℕ), (l.map (fun t ↦ t.2.2)).sum ≤ M ∧
      (∀ t ∈ l, I ≤ t.1 ∧ IsProjectiveIdeal t.1 ∧ 0 < t.2.2 ∧ DimDegree t.1 t.2.1 t.2.2 ∧
        t.2.1 ≤ 4 ∧ X (threeSpaceEntryIndex e 0) ∉ t.1) ∧
      ∀ z : Vec k 6561, z ≠ 0 → (z ∈ zeroLocus k I ↔ ∃ t ∈ l, z ∈ zeroLocus k t.1) := by
  obtain ⟨d,images⟩ := parametrizedImage_complexity 20 1 6561 b 5
  refine ⟨d*(d+1)^d,?_⟩
  intro k _ _ e S cx dim
  let Z := threeSpaceMinorCone e S
  have image : Z = parametrizedImage S (scaledMinor e) := by
    ext z
    constructor
    · rintro ⟨W,hw,a,rfl⟩
      exact ⟨W,hw,fun _ ↦ a,funext fun j ↦ scaledMinor_value e W _ j⟩
    · rintro ⟨W,hw,a,rfl⟩
      exact ⟨W,hw,a 0,funext fun j ↦ (scaledMinor_value e W a j).symm⟩
  have bounded : complexity Z d := by
    rw [image]
    apply images _ _ _ cx
    intro j
    unfold scaledMinor
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X]
    apply Nat.add_le_add_left (show _ ≤ 4 from ?_) 1
    apply (totalDegree_det_le (d := 1) ?_).trans (by simp)
    intro i l
    dsimp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply]
    cases e.symm (finFunctionFinEquiv.symm j l) <;> simp
  have dimension : affineDim Z ≤ (5 : ℕ) := by
    rw [image]
    exact (parametrizedImage_dimension ..).trans
      (add_le_add (affineDim_le_of_dimAtMost dim) (le_refl (1 : WithBot ℕ∞)))
  obtain ⟨l,total,pieces,cover⟩ := constructibleCone_chartDegree (N := 6560) Z bounded
    (threeSpaceEntryIndex e 0) (by
      rintro _ ⟨W,_,a,rfl⟩ nz
      simpa only [Pi.smul_apply, smul_eq_mul, threeSpaceMinorVector_pivot, mul_one] using
        (show a ≠ 0 from fun eq ↦ nz (eq ▸ zero_smul _ _)))
    (by rintro a _ ⟨W,hw,t,rfl⟩; exact ⟨W,hw,a*t,mul_smul ..⟩)
  refine ⟨l,total,?_,cover⟩
  intro t ht
  obtain ⟨le,prime,pos,degree,pivot⟩ := pieces t ht
  have drop := (ringKrullDim_le_of_surjective (Ideal.Quotient.factor le)
    (Ideal.Quotient.factor_surjective le)).trans dimension
  rw [coneDimension_of_dimDegree _ prime degree] at drop
  have n : t.2.1+1 ≤ 5 := by exact_mod_cast drop
  exact ⟨le,prime,pos,degree,by omega,pivot⟩

end DimensionGrowth
