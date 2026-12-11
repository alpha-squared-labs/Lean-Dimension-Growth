/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonBertiniNormals
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection

/-! Effective Bertini for the simultaneous sections used in Hooley's
second moment. The rows are chosen over the original field, while the
exceptional loci and the singularity tests are geometric. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.Marmon

private def indicator (p : Prop) : ℕ := if p then 1 else 0

private theorem ncard_eq_sum {α : Type*} [Fintype α] (p : α → Prop) :
    ({x | p x} : Set α).ncard = ∑ x, indicator (p x) := by
  simpa only [indicator, Finset.sum_boole, Nat.cast_id, Set.ncard_eq_toFinset_card'] using
    congrArg Finset.card (show ({x | p x} : Set α).toFinset = Finset.univ.filter p by ext; simp)

/-- A union bound for ordered choices with exceptional sets depending
on the preceding choices. One exceptional fraction 1/(2t) per step
leaves at least half of all complete tuples. -/
theorem majority_of_successive_cuts {α : Type*} [Fintype α] (t B : ℕ) (pos : 0 < t)
    (small : (2*t)*B ≤ Fintype.card α) (good : (j : ℕ) → (Fin j → α) → Prop)
    (start : ∀ A, good 0 A)
    (step : ∀ j < t, ∀ A, good j A → ({v | ¬good (j+1) (Fin.snoc A v)} : Set α).ncard ≤ B) :
    Fintype.card (Fin t → α) ≤ 2*({A | good t A} : Set _).ncard := by
  let N := Fintype.card α
  let M := 2*t
  let bad (j : ℕ) := ({A | ¬good j A} : Set (Fin j → α)).ncard
  have next (j : ℕ) (hj : j < t) : bad (j+1) ≤ bad j * N + N^j*B := by
    let e := Equiv.prodComm _ _ |>.trans (Fin.snocEquiv (n := j) fun _ ↦ α)
    let f := fun A : Fin (j+1) → α ↦ indicator (¬good (j+1) A)
    have eq : bad (j+1) = ∑ A : Fin j → α, ∑ v : α, f (Fin.snoc A v) := by
      change ({A | ¬good (j+1) A} : Set _).ncard = _
      rw [ncard_eq_sum]
      change (∑ x, f x) = _
      rw [← e.sum_comp f, Fintype.sum_prod_type]
      rfl
    have fibre (A : Fin j → α) :
        (∑ v : α, f (Fin.snoc A v)) ≤ indicator (¬good j A)*N + B := by
      change (∑ v : α, indicator (¬good (j+1) (Fin.snoc A v))) ≤ _
      apply (ncard_eq_sum (fun v ↦ ¬good (j+1) (Fin.snoc A v))).symm.le.trans
      by_cases h : good j A
      · simpa [h, indicator] using step j hj A h
      · simpa [h, N, indicator] using (Set.ncard_le_card (s := {v | ¬good (j+1) (Fin.snoc A v)})).trans
          (Nat.le_add_right (Nat.card α) B)
    rw [eq]
    apply (Finset.sum_le_sum fun A _ ↦ fibre A).trans_eq
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, bad, N, ncard_eq_sum]
  have bound : ∀ j ≤ t, M*bad j ≤ j*N^j := by
    intro j
    induction j with
    | zero => simp [bad, start]
    | succ j ih =>
      intro hj
      have part := Nat.mul_le_mul_right N (ih (by omega))
      have unit := Nat.mul_le_mul_left (N^j) small
      calc
        M*bad (j+1) ≤ M*(bad j*N + N^j*B) := Nat.mul_le_mul_left _ (next j (by omega))
        _ = M*bad j*N + N^j*((2*t)*B) := by dsimp only [M]; ring
        _ ≤ (j*N^j)*N + N^j*N := Nat.add_le_add part unit
        _ = (j+1)*N^(j+1) := by ring
  have half : 2*bad t ≤ N^t := by
    have last := bound t le_rfl
    rw [show M*bad t = t*(2*bad t) by dsimp [M]; ring] at last
    exact Nat.le_of_mul_le_mul_left last pos
  have all := Set.ncard_add_ncard_compl ({A | good t A} : Set (Fin t → α))
  change _ + bad t = _ at all
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at all ⊢
  change 2*bad t ≤ (Fintype.card α)^t at half
  omega

/-- Only O(q^(n−1)) rational normals fail a single geometric cut in
n-space. The bound is independent of the original field, which need
not contain the coefficients of the varieties being cut. -/
theorem bertiniBadCount (n r b s : ℕ) (hr : r < n+1) (hs : 0 < s) :
    ∃ C : ℕ, ∀ (k : Type) [Field k] [Fintype k] (fs : Fin r → Poly (Alg k) (n+1)) (ds : Fin r → ℕ),
    (∀ i, (fs i).IsHomogeneous (ds i+1)) → (∀ i, ds i+1 ≤ b) →
    affineDim (locus fs) = ↑(n+1-r) → dimAtMost (singularCI fs) s →
    ({v : Vec k (n+1) | let gs := Fin.snoc fs (linForm (extendVec (algebraMap k (Alg k)) v))
      ¬(affineDim (locus gs) = ↑(n-r) ∧ dimAtMost (singularCI gs) (s-1 : ℕ))} : Set _).ncard
        ≤ C*(Fintype.card k)^n := by
  obtain ⟨B, cut⟩ := bertiniCutNormals n r b s hr hs
  obtain ⟨c, count⟩ := finiteFieldConstructible_count B (n+1)
  refine ⟨⌈c⌉₊, ?_⟩
  intro k _ _ fs ds hom bound dim sing
  obtain ⟨Y, cx, cap, avoid⟩ := cut (Alg k) fs ds hom bound dim sing
  have sub : {v : Vec k (n+1) | let gs := Fin.snoc fs (linForm (extendVec (algebraMap k (Alg k)) v))
      ¬(affineDim (locus gs) = ↑(n-r) ∧ dimAtMost (singularCI gs) (s-1 : ℕ))} ⊆ {v | geomGrid Y v} := by
    intro v bad
    by_contra h
    exact bad (avoid _ h)
  apply (Set.ncard_le_ncard sub).trans
  have est := (count k Y n cx cap).2.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c)
    (pow_nonneg (Nat.cast_nonneg (Fintype.card k)) n))
  dsimp only [residueSize] at est
  exact_mod_cast est

private theorem geometric_section_snoc {k : Type} [Field k] {n r j : ℕ} (fs : Fin r → Poly k n)
    (A : Fin j → Vec k n) (v : Vec k n) :
    (fun i ↦ geometric (sectionForms fs (Fin.snoc A v) i)) =
      Fin.snoc (fun i ↦ geometric (sectionForms fs A i)) (linForm (extendVec (algebraMap k (Alg k)) v)) := by
  have comp {U V : Type} (f : U → V) {a : ℕ} (g : Fin a → U) (u : U) :
      (fun i ↦ f (Fin.snoc (α := fun _ ↦ U) g u i)) = Fin.snoc (fun i ↦ f (g i)) (f u) := by
    funext i
    cases i using Fin.lastCases <;> simp
  have concat {U : Type} {a d : ℕ} (f : Fin a → U) (g : Fin d → U) (u : U) :
      Fin.append f (Fin.snoc g u) = Fin.snoc (Fin.append f g) u := by
    simp only [Fin.snoc_eq_append, Fin.append_assoc]
    rfl
  simp only [sectionForms, comp, concat]
  funext i
  cases i using Fin.lastCases <;> simp [geometric, linForm, extendVec]

/-- Effective Bertini for a prescribed number of cuts. The uniform
threshold works over all finite fields, including nonprime fields. -/
theorem smoothSectionDensity_at (n r b t : ℕ) (pos : 0 < t) (room : t < n+1-r-1) :
    ∃ q₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], q₀ < Fintype.card k →
    ∀ (fs : Fin r → Poly k (n+1)) (ds : Fin r → ℕ),
    (∀ i, 1 ≤ ds i ∧ ds i ≤ b ∧ (fs i).IsHomogeneous (ds i)) →
    affineDim (locus (fun i ↦ geometric (fs i))) = ↑(n+1-r) →
    dimAtMost (singularCI (fun i ↦ geometric (fs i))) t →
    Fintype.card (Fin t → Vec k (n+1)) ≤ 2*({A : Fin t → Vec k (n+1) | smoothSection fs A} : Set _).ncard := by
  choose C one using fun j : Fin t ↦ bertiniBadCount n (r+j) (max 1 b) (t-j)
    (by have := j.isLt; omega) (by have := j.isLt; omega)
  let U := ∑ j, C j
  have maxC (j : Fin t) : C j ≤ U := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (C i)) (Finset.mem_univ j)
  refine ⟨2*t*U, ?_⟩
  intro k _ _ large fs ds deg dim sing
  let q := Fintype.card k
  let gs (j : ℕ) (A : Fin j → Vec k (n+1)) := fun i ↦ geometric (sectionForms fs A i)
  let good (j : ℕ) (A : Fin j → Vec k (n+1)) :=
    affineDim (locus (gs j A)) = ↑(n+1-(r+j)) ∧ dimAtMost (singularCI (gs j A)) (t-j : ℕ)
  have small : 2*t*(U*q^n) ≤ Fintype.card (Vec k (n+1)) := by
    rw [show Fintype.card (Vec k (n+1)) = q^(n+1) by simp [Vec,q], pow_succ, mul_comm (q^n), ←mul_assoc]
    exact Nat.mul_le_mul_right _ large.le
  have start (A) : good 0 A := by
    have same : gs 0 A = fun i ↦ geometric (fs i) := by
      funext i
      exact congrArg geometric (Fin.append_left fs (fun j ↦ linForm (A j)) i)
    simpa only [good, same, Nat.add_zero, Nat.sub_zero] using And.intro dim sing
  have step (j) (hj : j < t) (A) (prev : good j A) :
      ({v | ¬good (j+1) (Fin.snoc A v)} : Set _).ncard ≤ U*q^n := by
    let ix : Fin t := ⟨j,hj⟩
    let D := Fin.append ds (fun _ : Fin j ↦ 1)
    have all := sectionForms_degrees fs A ds deg
    have positive (i) : 1 ≤ D i := (all i).1
    have plus (i) : D i-1+1 = D i := Nat.sub_add_cancel (positive i)
    have hom (i) : (gs j A i).IsHomogeneous (D i-1+1) := by
      rw [plus]
      exact (all i).2.2.map _
    have cub (i) : D i-1+1 ≤ max 1 b := (plus i).le.trans (all i).2.1
    have count := one ix k (gs j A) (fun i ↦ D i-1) hom cub prev.1 prev.2
    apply le_trans _ (Nat.mul_le_mul_right (q^n) (maxC ix))
    have dim' : n+1-(r+(j+1)) = n-(r+j) := by omega
    have sing' : t-(j+1) = t-j-1 := by omega
    simpa only [good, gs, geometric_section_snoc, dim', sing', ix, q] using count
  have result := majority_of_successive_cuts t (U*q^n) pos small good start step
  simpa only [good, gs, Nat.sub_self, Nat.cast_zero, smoothSection] using result

/-- The density input to the Hooley–Katz second moment, with a single
threshold for all permissible singular dimensions and coefficients. -/
theorem smoothSectionDensity_allFields : SmoothSectionDensityIn (fun _ _ ↦ True) := by
  intro N r b hr
  cases N with
  | zero => omega
  | succ n =>
    let J := {j : Fin (n+1) // 0 < j.val ∧ j.val < n+1-r-1}
    let Q (i : J) := (smoothSectionDensity_at n r b i.val i.property.1 i.property.2).choose
    refine ⟨Finset.univ.sup Q, ?_⟩
    intro k _ _ _ large fs ds deg dim t pos room sing
    let i : J := ⟨⟨t,by omega⟩, pos, room⟩
    have lt : Q i < Fintype.card k := lt_of_le_of_lt (Finset.le_sup (f := Q) (Finset.mem_univ i)) large
    exact (smoothSectionDensity_at n r b i.val i.property.1 i.property.2).choose_spec k lt fs ds deg dim sing

/-- Specialization to prime fields. -/
theorem smoothSectionDensity : SmoothSectionDensity := by
  intro n r b hr
  obtain ⟨q, density⟩ := smoothSectionDensity_allFields n r b hr
  exact ⟨q, fun k _ _ _ ↦ density k trivial⟩

end DimensionGrowth.Marmon
