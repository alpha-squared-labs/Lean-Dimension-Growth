/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.PolarCut
public import DimensionGrowth.Sharp.LineBudget
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic

/-! Incidence of the two columns of a short line with a hypersurface. On either
part of the partition, the height induction is applied to one column only. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpQuartic

def onLines {K : Type} [Field K] {n : ℕ} (F : Poly K n) :=
  {U : Submodule K (Vec K n) | finrank K U = 2 ∧ ∀ x ∈ U, eval x F = 0}

def pairSet {K : Type} [Field K] [NumberField K] {n : ℕ} (F : Poly K n) (X Y : ℝ) :=
  {w : Fin 2 → Vec K n | w 0 ∈ integralBox K n X ∧ w 1 ∈ integralBox K n Y ∧
    Submodule.span K (Set.range w) ∈ onLines F}

private theorem countImage {α β : Type*} {S : Set α} {A : ℝ} (f : α → β)
    (bound : CardBound S A) : CardBound (f '' S) A :=
  ⟨bound.1.image f,(Nat.cast_le.mpr (Set.ncard_image_le bound.1)).trans bound.2⟩

theorem pairCount (K : Type) [Field K] [NumberField K] (m k : ℕ) (hm : 2 ≤ m) :
    ∃ C > (0:ℝ), ∀ F : Poly K (m+2), geoForm (k+2) F →
      ∀ X Y W M : ℝ, 1 ≤ X → 1 ≤ Y → 2*X ≤ W → 2*Y ≤ W → 1 ≤ M →
      (∀ R, 2 ≤ R → R ≤ W → CardBound (atHeight (hypersurface F) R) (M*R^m)) →
      CardBound (pairSet F X Y) (C*M*(X*Y)^m) := by
  obtain ⟨A,ha,cone⟩ := truncatedConeBox K (m+2) m hm
  obtain ⟨D,hd,cut⟩ := polarProperCut K m k hm
  refine ⟨2*A*D,by positivity,?_⟩
  intro F geo X Y W M hx hy xw yw hM points
  have xp := zero_lt_one.trans_le hx
  have yp := zero_lt_one.trans_le hy
  have mp := zero_lt_one.trans_le hM
  have full (T : ℝ) (ht : 1 ≤ T) (small : 2*T ≤ W) :
      CardBound (zeroBox F T) (A*M*T^m) := by
    have hit : ∀ x ∈ {x | eval x F = 0}, ∀ h : x ≠ 0,
        Projectivization.mk K x h ∈ hypersurface F := by
      rintro x (van : eval x F = 0) h
      obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep K x h
      change eval (Projectivization.mk K x h).rep F = 0
      change (a:K) • x = (Projectivization.mk K x h).rep at rep
      rw [←rep,geo.1.eval_smul,van,mul_zero]
    exact (cone M hM (hypersurface F) _ hit T ht
      (fun R hr short ↦ points R hr (short.trans small))).subset (fun _ h ↦ ⟨h.2,h.1⟩)
  let P := {x ∈ zeroBox F X | x ∉ vertex F}
  let Z := {x ∈ zeroBox F X | x ∈ vertex F}
  obtain ⟨G,hg,nz,van⟩ := vertexPartial geo
  have cp : CardBound P (A*M*X^m) := (full X hx xw).subset (fun _ h ↦ h.1)
  have cz : CardBound Z (D*X^m) :=
    (cut F G geo hg nz X hx).subset (fun x h ↦ ⟨h.1,van x h.2⟩)
  let g (x y : Vec K (m+2)) := ![x,y]
  let R (x : P) := g x.val '' {y ∈ zeroBox F Y | eval y (polar F x.val) = 0}
  let S (x : Z) := g x.val '' zeroBox F Y
  have second (x : P) : CardBound (R x) (D*Y^m) := by
    have hom : (polar F x.val).IsHomogeneous (k+1) := IsHomogeneous.sum _ _ _ fun i _ ↦ by
      rw [smul_eq_C_mul]
      exact (show (pderiv i F).IsHomogeneous (k+1) from geo.1.pderiv).C_mul _
    exact countImage _ (cut F _ geo hom x.property.2 Y hy)
  have q := cardBound_of_set_cover cp (⋃ x, R x) R (fun _ h ↦ Set.mem_iUnion.mp h)
    (by positivity : 0 ≤ D*Y^m) second
  have z := cardBound_of_set_cover cz (⋃ x, S x) S (fun _ h ↦ Set.mem_iUnion.mp h)
    (by positivity : 0 ≤ A*M*Y^m) (fun x ↦ countImage (g x.val) (full Y hy yw))
  refine ((q.union z).subset ?_).weaken (le_of_eq (by rw [mul_pow]; ring))
  rintro w ⟨x,y,_,line⟩
  have mem (i) : w i ∈ Submodule.span K (Set.range w) :=
    Submodule.subset_span (Set.mem_range_self i)
  have sx : w 0 ∈ zeroBox F X := ⟨x,line _ (mem 0)⟩
  have sy : w 1 ∈ zeroBox F Y := ⟨y,line _ (mem 1)⟩
  have eq : g (w 0) (w 1) = w := by funext i; fin_cases i <;> rfl
  by_cases v : w 0 ∈ vertex F
  · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨w 0,sx,v⟩,w 1,sy,eq⟩)
  · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨w 0,sx,v⟩,w 1,
      ⟨sy,polar_vanishes_on_subspace line (mem 0) _ (mem 1)⟩,eq⟩)

end DimensionGrowth.SharpQuartic
