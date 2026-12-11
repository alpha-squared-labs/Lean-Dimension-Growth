/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.PlaneChartHeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.NormalSectionSingularPoints
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Uniform height counts for low-dimensional constructible families in the
original pivot charts. The pivot minor and the minors with one column
replaced give the tuple (1,W) without any coefficient depending on a point. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Ordered maximal minors of the normalized graph frame in the original coordinate order. -/
@[expose] def grassmannChartMinors {k : Type} [Field k] {r s n : ℕ} (e : Fin r ⊕ Fin s ≃ Fin n)
    (W : Vec k (r*s)) : (Fin r → Fin n) → k :=
  rowMinor (Matrix.of fun i j ↦ Sum.elim ((1 : Matrix (Fin r) (Fin r) k) i)
    ((entryMatrix W) i) (e.symm j))

/-- The pivot and one-column replacements recover (1,W) in all the normalized frames.
The choice of columns is independent of the field and the chart entries. -/
@[expose] def grassmannChartEntryColumns {r s n : ℕ} (e : Fin r ⊕ Fin s ≃ Fin n) :
    Fin (r*s+1) → (Fin r → Fin n) :=
  let cols (p : Fin r × Fin s) (l : Fin r) := if l = p.1 then e (.inr p.2) else e (.inl l)
  Fin.cons (e ∘ Sum.inl) (cols ∘ finProdFinEquiv.symm)

theorem grassmannChartMinor_entries {k : Type} [Field k] {r s n : ℕ}
    (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec k (r*s)) :
    grassmannChartMinors e W ∘ grassmannChartEntryColumns e = Fin.cons 1 W := by
  funext l
  cases l using Fin.cases with
  | zero =>
    change Matrix.det _ = 1
    rw [← Matrix.det_one (n := Fin r) (R := k)]
    congr 1
    ext i j
    simp [grassmannChartEntryColumns]
  | succ j =>
    obtain ⟨⟨i,h⟩,rfl⟩ := (finProdFinEquiv : Fin r × Fin s ≃ Fin (r*s)).surjective j
    let v (u : Fin r) := entryMatrix W u h
    let M : Matrix (Fin r) (Fin r) k := (1 : Matrix (Fin r) (Fin r) k).updateCol i v
    have minor : grassmannChartMinors e W (grassmannChartEntryColumns e ((finProdFinEquiv (i,h)).succ)) = M.det := by
      apply congrArg Matrix.det
      ext u l
      by_cases hl : l = i <;> simp [grassmannChartEntryColumns, hl, M, v]
    simpa only [Function.comp_apply, minor, M, ← Matrix.cramer_apply, Matrix.cramer_one,
      one_apply_eq_self, Fin.cons_succ] using (show v i = W (finProdFinEquiv (i,h)) from rfl)

theorem grassmannChartMinor_height {K : Type} [Field K] [NumberField K] {r s n : ℕ}
    (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec K (r*s)) :
    Height.mulHeight (grassmannChartMinors e W) = planeHeight (LinearMap.range (chartSectionMap e W)) := by
  let J := chartSectionMap e W
  let b := (Pi.basisFun K (Fin r)).map (LinearEquiv.ofInjective J (chartSectionMap_injective e W))
  rw [planeHeight_eq_basisMinors _ b]
  apply congrArg Height.mulHeight
  apply congrArg rowMinor
  ext i j
  change _ = J (Pi.basisFun K (Fin r) i) j
  obtain ⟨j,rfl⟩ := e.surjective j
  cases j <;> simp [J, chartSectionMap, chartVector, Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]

/-- Every coordinate of (1,W) is an ordered maximal minor of the normalized
frame. This includes the pivot minor, so the bound holds at every height. -/
theorem grassmannChart_height_le {K : Type} [Field K] [NumberField K] {r s n : ℕ}
    (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec K (r*s)) :
    Height.mulHeight (Fin.cons 1 W) ≤ planeHeight (LinearMap.range (chartSectionMap e W)) := by
  rw [← grassmannChartMinor_height, ← grassmannChartMinor_entries e W]
  exact Height.mulHeight_comp_le _ _

private def chartConeMap (k : Type) [Field k] (m : ℕ) : Fin (m+1) → Poly k (m+1) :=
  let t : Poly k (m+1) := X ((0 : Fin 1).natAdd m)
  Fin.cons t (fun i ↦ t * X (i.castAdd 1))

private theorem chartConeMap_value {k : Type} [Field k] {m : ℕ} (w : Vec k m) (t : Vec k 1) :
    (fun j ↦ eval (Fin.append w t) (chartConeMap k m j)) = t 0 • Fin.cons 1 w := by
  funext j
  cases j using Fin.cases <;> simp [chartConeMap, Pi.smul_apply]

/-- Rational chart matrices in a geometric constructible set of affine
dimension at most d have count O(B^(d+1)) in the original Plücker height.
The constant is chosen before the geometric set, the pivot and the height. -/
theorem grassmannChart_heightCount (K : Type) [Field K] [NumberField K] (r s n b d : ℕ) :
    ∃ C > (0:ℝ), ∀ (e : Fin r ⊕ Fin s ≃ Fin n) (S : Set (Vec (Alg K) (r*s))),
      complexity S b → dimAtMost S d → ∀ B ≥ (1:ℝ),
      CardBound {W : Vec K (r*s) | extendVec (algebraMap K (Alg K)) W ∈ S ∧
        planeHeight (LinearMap.range (chartSectionMap e W)) ≤ B} (C*B^(d+1)) := by
  let m := r*s
  let ι := algebraMap K (Alg K)
  let f := chartConeMap (Alg K) m
  obtain ⟨D, images⟩ := parametrizedImage_complexity m 1 (m+1) b 2
  obtain ⟨C,hC,count⟩ := constructibleCone_heightCount K (m+1) D (d+1)
  refine ⟨C,hC,?_⟩
  intro e S comp dim B hB
  let Z := parametrizedImage S f
  have cx : complexity Z D := images _ S f comp (fun j ↦ by
    cases j using Fin.cases with
    | zero => simp [f,chartConeMap]
    | succ j => exact (totalDegree_mul ..).trans (by simp))
  have zd : dimAtMost Z (d+1:ℕ) := dimAtMost_of_affineDim_le Z ((parametrizedImage_dimension S f).trans
    (by simpa using add_le_add_left (affineDim_le_of_dimAtMost dim) (1 : WithBot ℕ∞)))
  have cone (x : Vec (Alg K) (m+1)) (hx : x ∈ Z) (a : Alg K) : a • x ∈ Z := by
    obtain ⟨v,hv,t,rfl⟩ := hx
    exact ⟨v,hv,fun _ ↦ a*t 0,by simp only [f,chartConeMap_value,smul_smul]⟩
  have bound := count Z cx zd cone B hB
  let w (v : Vec K m) : Vec K (m+1) := Fin.cons 1 v
  have nz (v : Vec K m) : w v ≠ 0 := fun zero ↦ one_ne_zero (congrFun zero 0)
  let p (v : Vec K m) : Point K (m+1) := Projectivization.mk K (w v) (nz v)
  have inj : Function.Injective p := by
    intro v u eq
    obtain ⟨a,eq'⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp eq
    have one : a = 1 := by simpa [w] using congrFun eq' 0
    exact funext fun j ↦ by simpa [w,one] using (congrFun eq' j.succ).symm
  let source := {W : Vec K (r*s) | extendVec ι W ∈ S ∧ planeHeight (LinearMap.range (chartSectionMap e W)) ≤ B}
  have into : Set.MapsTo p source (atHeight {q : Point K (m+1) | extendVec ι q.rep ∈ Z} B) := by
    intro v hv
    obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep K (w v) (nz v)
    have cast : extendVec ι ((p v).rep) = ι (a:K) • Fin.cons 1 (extendVec ι v) := by
      rw [show (p v).rep = (a:K) • w v from rep.symm]
      funext j
      cases j using Fin.cases <;> simp [w,extendVec]
    refine ⟨⟨_,hv.1,fun _ ↦ ι (a:K),(chartConeMap_value ..).trans cast.symm⟩,?_⟩
    change (Projectivization.mk K (w v) (nz v)).mulHeight ≤ B
    rw [Projectivization.mulHeight_mk]
    exact (grassmannChart_height_le e v).trans hv.2
  exact ⟨Set.Finite.of_injOn into inj.injOn bound.1,
    (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ into inj.injOn bound.1)).trans bound.2⟩

end DimensionGrowth
