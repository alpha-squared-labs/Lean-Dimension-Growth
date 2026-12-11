/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreFibreSectionCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoSpanPencilCases

/-! If the four geometric normal coordinates are an invertible change
of four individual original coordinates, erasing the other coordinates
is an integral section with no enlargement of the original box. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

@[expose] def coordinateSegreFibre {K : Type} [Field K] {n : ℕ} (F : Poly K n) : Prop :=
  ∃ (j : Fin 4 ↪ Fin n) (T : Vec (Alg K) 4 ≃ₗ[Alg K] Vec (Alg K) 4)
    (L : Vec (Alg K) n →ₗ[Alg K] (Vec (Alg K) 4 × Vec (Alg K) 4)) (G : Poly (Alg K) 4),
    Function.Surjective L ∧ (∀ x,(L x).2=T (x ∘ j)) ∧
      ∀ x,eval x (geometric F)=dot (L x).1 (segreFourValues (L x).2)+eval (L x).2 G

theorem coordinateSegreFibre_bounded {K : Type} [Field K] [NumberField K] {n : ℕ} {F : Poly K n}
    (shape : coordinateSegreFibre F) : ∃ D : SegreFibreSection F,D.bounded 1 := by
  classical
  obtain ⟨j,T,L,G,sur,normal,equation⟩ := shape
  let mask (i : Fin n) : K := if i∈Set.range j then 1 else 0
  let M := Matrix.diagonal mask
  let S := M.mulVecLin
  let φ := algebraMap K (Alg K)
  let Q := (S.toMatrix'.map φ).mulVecLin
  have original (x : Vec K n) (i) : S x i=if i∈Set.range j then x i else 0 := by
    simp [S,M,mask,Matrix.mulVec_diagonal,ite_mul]
  have geom (x : Vec (Alg K) n) (i) : Q x i=if i∈Set.range j then x i else 0 := by
    change ((M.mulVecLin.toMatrix').map φ).mulVec x i=_
    rw [Matrix.toMatrix'_mulVecLin,show M=Matrix.diagonal mask from rfl,Matrix.diagonal_map φ.map_zero,Matrix.mulVec_diagonal]
    change φ (if i∈Set.range j then 1 else 0)*x i=_
    split <;> simp
  let D : SegreFibreSection F := {
    sectionMap := S
    frame := L
    onto := sur
    residual := G
    values := equation
    normal := fun x ↦ by
      rw [normal,normal]
      apply congrArg T
      funext h
      change Q x (j h)=x (j h)
      simp only [geom,Set.mem_range_self,ite_true]
    kills := fun x zero ↦ by
      have killed : x ∘ j=0 := T.map_eq_zero_iff.mp ((normal x).symm.trans zero)
      funext i
      change Q x i=0
      rw [geom]
      split
      · rename_i h
        obtain ⟨t,rfl⟩ := h
        exact congrFun killed t
      · rfl }
  refine ⟨D,?_⟩
  intro B big x hx
  rw [one_mul]
  have coord (i) : integralWidth (S x i) B := by
    rw [original]
    split
    · exact ⟨hx.1 i,hx.2 i⟩
    · exact ⟨isIntegral_zero,fun v ↦ by simp [finrank_pos.ne']; exact zero_le_one.trans big⟩
  exact ⟨fun i ↦ (coord i).1,fun i ↦ (coord i).2⟩

theorem coordinateSegreFibre_sharp (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 4≤n)
    (det : sharp K n (fun F _ ↦ determinantSection (geometric F) 1)) :
    sharp K n (fun F _ ↦ coordinateSegreFibre F) := by
  obtain ⟨C,pos,count⟩ := boundedSegreFibreSection_sharp K n hn 1 det
  exact ⟨C,pos,fun F geo B big h ↦ count F geo B big (coordinateSegreFibre_bounded h)⟩

/-- The ten-coordinate high-height input can discard every system
with a normal section of any prescribed constant box dilation. -/
theorem eightSpanTenHigh_iff_outsideBoundedSegre
    (A : ℝ)
    (det : ∀ (K : Type) [Field K] [NumberField K],sharp K 10 (fun F _ ↦ determinantSection (geometric F) 1)) :
    eightSpanTenHighCount ↔ ∀ (K : Type) [Field K] [NumberField K],∃ M≥(1:ℝ),withEpsilon K 10
      (fun F B ↦ eightSpanPencilFamily M F B ∧ B^(4/7:ℝ)<coeffHeight F ∧ ¬∃ D : SegreFibreSection F,D.bounded A) := by
  constructor
  · intro all K _ _
    obtain ⟨M,oneM,count⟩ := all K
    exact ⟨M,oneM,count.monoFamily fun _ _ _ h ↦ ⟨h.1,h.2.1⟩⟩
  intro outside K _ _
  obtain ⟨M,oneM,count⟩ := outside K
  have split := (boundedSegreFibreSection_sharp K 10 (by decide) A (det K)).withEpsilon
  refine ⟨M,oneM,(split.union count).monoFamily ?_⟩
  rintro F B _ ⟨family,above⟩
  by_cases good : ∃ D : SegreFibreSection F,D.bounded A
  · exact Or.inl good
  · exact Or.inr ⟨family,above,good⟩

end DimensionGrowth
