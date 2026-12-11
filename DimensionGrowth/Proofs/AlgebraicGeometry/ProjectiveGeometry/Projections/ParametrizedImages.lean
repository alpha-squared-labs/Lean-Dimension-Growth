/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedEquations
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

/-! Images of a bounded affine family with a block of free parameters.
These estimates apply to the change-of-basis matrices on a Grassmann chart. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- The image of a polynomial map on S × 𝔸ᵃ in the chosen coordinates. -/
def parametrizedImage {n a m : ℕ} (S : Set (Vec k n)) (F : Fin m → Poly k (n + a)) :
    Set (Vec k m) :=
  {z | ∃ x ∈ S, ∃ t : Vec k a, (fun i ↦ eval (Fin.append x t) (F i)) = z}

private theorem finiteType_dimension_le_of_injective {A B : Type} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (f : A →ₐ[k] B) (hf : Function.Injective f) : ringKrullDim A ≤ ringKrullDim B := by
  rcases subsingleton_or_nontrivial A with h | h
  · exact (ringKrullDim_eq_bot_of_subsingleton (R := A)).le.trans bot_le
  obtain ⟨s, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg k A
  have dim : ringKrullDim A = (s : WithBot ℕ∞) := by
    algebraize [g.toRingHom]
    let : FaithfulSMul (Poly k s) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
    simpa only [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin] using
      dimension_eq_of_integral_extension (R := Poly k s) (A := A)
  let u := f.comp g
  have eq : aeval (R := k) (fun i ↦ u (X i)) = u := by ext i; simp
  rw [dim]
  exact independent_coordinates_le_dimension (x := fun i ↦ u (X i))
    (algebraicIndependent_iff_injective_aeval.mpr (by rw [eq]; exact hf.comp hg))

set_option maxHeartbeats 600000 in
/-- The image has dimension at most dim(S)+a, allowing an arbitrary
set S, empty fibres, and arbitrary polynomial coordinates in the image. -/
theorem parametrizedImage_dimension {n a m : ℕ} (S : Set (Vec k n)) (F : Fin m → Poly k (n + a)) :
    affineDim (parametrizedImage S F) ≤ affineDim S + a := by
  let I := vanishingIdeal k S
  let Q := Poly k n ⧸ I
  let A := Poly Q a
  let q := Ideal.Quotient.mkₐ k I
  let v : Fin (n + a) → A := Fin.append (fun i ↦ C (q (X i))) (fun j ↦ X j)
  let p : Poly k (n + a) →ₐ[k] A := aeval v
  let f : Poly k m →ₐ[k] A := aeval fun i ↦ p (F i)
  let J := RingHom.ker f.toRingHom
  have ker : J ≤ vanishingIdeal k (parametrizedImage S F) := by
    intro g hg z hz
    obtain ⟨x, hx, t, rfl⟩ := hz
    let hI (g : Poly k n) (hg : g ∈ I) : aeval x g = 0 := hg x hx
    let atX : Q →ₐ[k] k := Ideal.Quotient.liftₐ I (aeval x) hI
    let atXT : A →+* k := eval₂Hom atX.toRingHom t
    let ev : A →ₐ[k] k :=
      { atXT with
        commutes' := fun u ↦ by
          change eval₂ atX.toRingHom t (C (algebraMap k Q u)) = _
          simp }
    have onInputs : ev.comp p = aeval (R := k) (Fin.append x t) := by
      ext i
      cases i using Fin.addCases with
      | left i =>
        change ev (aeval v (X (i.castAdd a))) = _
        simp only [aeval_X, v, Fin.append_left]
        change eval₂ atX.toRingHom t (C (q (X i))) = x i
        rw [eval₂_C]
        exact aeval_X x i
      | right i =>
        change ev (aeval v (X (i.natAdd n))) = _
        simp only [aeval_X, v, Fin.append_right]
        exact eval₂_X _ _ _
    have onOutputs : ev.comp f = aeval (R := k) (fun i ↦ eval (Fin.append x t) (F i)) := by
      ext i
      simpa only [f, AlgHom.comp_apply, aeval_X, MvPolynomial.aeval_eq_eval]
        using DFunLike.congr_fun onInputs (F i)
    change aeval (R := k) (fun i ↦ eval (Fin.append x t) (F i)) g = 0
    rw [← onOutputs, AlgHom.comp_apply, show f g = 0 from hg, map_zero]
  calc
    _ ≤ ringKrullDim (Poly k m ⧸ J) := ringKrullDim_le_of_surjective
      (Ideal.Quotient.factor ker) (Ideal.Quotient.factor_surjective ker)
    _ ≤ ringKrullDim A := finiteType_dimension_le_of_injective (k := k) (A := Poly k m ⧸ J) (B := A)
      (Ideal.kerLiftAlg f) (Ideal.kerLiftAlg_injective f)
    _ = _ := by simp [A, Q, I, affineDim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]

private theorem complexity_mono_bound {n b d : ℕ} {S : Set (Vec k n)} (h : complexity S b)
    (bd : b ≤ d) : complexity S d := by
  obtain ⟨hn, parts, len, charts, eq⟩ := h
  exact ⟨hn.trans bd, parts, len.trans bd, fun u hu ↦ ⟨((charts u hu).1).trans bd,
    fun f hf ↦ ((charts u hu).2 f hf).trans bd⟩, eq⟩

theorem complexity_union_add {n b d : ℕ} {S T : Set (Vec k n)}
    (hs : complexity S b) (ht : complexity T d) : complexity (S ∪ T) (b + d) := by
  obtain ⟨hn, s, ls, bs, rfl⟩ := hs
  obtain ⟨_, t, lt, bt, rfl⟩ := ht
  refine ⟨by omega, s ++ t, by simpa using Nat.add_le_add ls lt, fun u hu ↦ ?_, ?_⟩
  · rcases List.mem_append.mp hu with hu | hu
    · exact ⟨(bs u hu).1.trans (by omega), fun f hf ↦ ((bs u hu).2 f hf).trans (by omega)⟩
    · exact ⟨(bt u hu).1.trans (by omega), fun f hf ↦ ((bt u hu).2 f hf).trans (by omega)⟩
  · ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
    aesop

/-- Combining t bounded presentations uses at most t times the chart budget. -/
theorem complexity_iUnion_fin {n b t : ℕ} (S : Fin t → Set (Vec k n))
    (h : ∀ i, complexity (S i) b) : complexity (⋃ i, S i) (n + t * b) := by
  induction t with
  | zero => exact ⟨by simp, [], by simp, by simp, by simp⟩
  | succ t ih =>
    rw [show (⋃ i, S i) = S 0 ∪ ⋃ i : Fin t, S i.succ by
      ext x; simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]]
    exact (show b + (n + t * b) = n + (t + 1) * b by ring) ▸
      complexity_union_add (h 0) (ih (fun i ↦ S i.succ) (fun i ↦ h _))

/-- A prime containing the intersection of two vanishing ideals contains
one of them, so a finite union preserves an upper dimension bound. -/
theorem dimAtMost_iUnion_fin {n d t : ℕ} (S : Fin t → Set (Vec k n))
    (h : ∀ i, dimAtMost (S i) d) : dimAtMost (⋃ i, S i) d := by
  induction t with
  | zero => exact Or.inl (by simp)
  | succ t ih =>
    let U := ⋃ i : Fin t, S i.succ
    have tail := ih (fun i ↦ S i.succ) (fun i ↦ h _)
    rw [show (⋃ i, S i) = S 0 ∪ U by ext x; simp [U, Fin.exists_fin_succ]]
    rcases h 0 with empty | ⟨d₀, hd₀, le₀⟩
    · simpa only [empty, Set.empty_union] using tail
    rcases tail with empty | ⟨d₁, hd₁, le₁⟩
    · change U = ∅ at empty
      simpa only [empty, Set.union_empty] using h 0
    apply dimAtMost_of_affineDim_le
    let I := vanishingIdeal k (S 0)
    let J := vanishingIdeal k U
    have eq : vanishingIdeal k (S 0 ∪ U) = I ⊓ J := by
      ext p
      change (∀ x ∈ S 0 ∪ U, eval x p = 0) ↔ (∀ x ∈ S 0, eval x p = 0) ∧ ∀ x ∈ U, eval x p = 0
      exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
        fun h x hx ↦ hx.elim (h.1 x) (h.2 x)⟩
    rw [affineDim, eq]
    apply quotientDimension_of_components
    intro P hp
    rcases hp.isPrime.inf_le.mp hp.le with le | le
    · have bd : ringKrullDim (Poly k n ⧸ I) ≤ (d : WithBot ℕ∞) := by
        change affineDim (S 0) ≤ _; rw [hd₀]; exact_mod_cast (show d₀ ≤ d by omega)
      exact (ringKrullDim_le_of_surjective (Ideal.Quotient.factor le) (Ideal.Quotient.factor_surjective le)).trans bd
    · have bd : ringKrullDim (Poly k n ⧸ J) ≤ (d : WithBot ℕ∞) := by
        change affineDim U ≤ _; rw [show affineDim U = d₁ from hd₁]; exact_mod_cast (show d₁ ≤ d by omega)
      exact (ringKrullDim_le_of_surjective (Ideal.Quotient.factor le) (Ideal.Quotient.factor_surjective le)).trans bd

/-- The image of a bounded-complexity chart family under a polynomial
map of bounded degree has bounded complexity, uniformly in all fields,
coefficients and geometric parameters. -/
theorem parametrizedImage_complexity (n a m b d : ℕ) :
    ∃ D, ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Set (Vec k n)) (F : Fin m → Poly k (n + a)),
      complexity S b → (∀ i, (F i).totalDegree ≤ d) → complexity (parametrizedImage S F) D := by
  classical
  let first := fun i : Fin n ↦ (i.castAdd a).castAdd m
  let input := Fin.castAdd m (n := n + a)
  let output := Fin.natAdd (n + a) (m := m)
  let B := b + m + d + 1
  obtain ⟨c, proj⟩ := uniform_coordinate_chart_projection B ((n + a) + m) m output
  refine ⟨m + b * c, ?_⟩
  intro k _ _ S F hS hF
  let graphEq (i : Fin m) : Poly k ((n + a) + m) := X (output i) - rename input (F i)
  let graph (U : Chart k n) : Chart k ((n + a) + m) :=
    ⟨U.equations.map (rename first) ++ List.ofFn graphEq, U.inequations.map (rename first)⟩
  have bounded (U : Chart k n) (hu : U.bounded b) : (graph U).bounded B := by
    obtain ⟨len, deg⟩ := hu
    refine ⟨by simp [graph, B]; omega, ?_⟩
    intro g hg
    simp only [graph, List.mem_append, List.mem_map, List.mem_ofFn] at hg
    rcases hg with ((⟨p, hp, rfl⟩ | ⟨i, rfl⟩) | ⟨p, hp, rfl⟩)
    · exact (totalDegree_rename_le ..).trans ((deg _ (List.mem_append_left _ hp)).trans (by dsimp [B]; omega))
    · exact (totalDegree_sub ..).trans (max_le ((totalDegree_X ..).le.trans (by dsimp [B]; omega))
        ((totalDegree_rename_le ..).trans ((hF i).trans (by dsimp [B]; omega))))
    · exact (totalDegree_rename_le ..).trans ((deg _ (List.mem_append_right _ hp)).trans (by dsimp [B]; omega))
  have point (U : Chart k n) (w : Vec k ((n + a) + m)) :
      w ∈ (graph U).carrier ↔ (w ∘ first) ∈ U.carrier ∧ ∀ i, eval (w ∘ input) (F i) = w (output i) := by
    simp only [Chart.carrier, graph, graphEq, Set.mem_ofPred_eq, List.forall_mem_append,
      List.forall_mem_map, List.forall_mem_ofFn_iff, eval_rename, map_sub, eval_X, sub_eq_zero]
    aesop
  have image (U : Chart k n) : parametrizedImage U.carrier F =
      (fun w ↦ w ∘ output) '' (graph U).carrier := by
    ext z
    constructor
    · rintro ⟨x, hx, t, rfl⟩
      let w := Fin.append (Fin.append x t) (fun i ↦ eval (Fin.append x t) (F i))
      refine ⟨w, (point U w).mpr ⟨?_, ?_⟩, ?_⟩
      · simpa [w, first, Function.comp_def] using hx
      · simp [w, output, input, Function.comp_def, -Fin.natAdd_eq_addNat]
      · funext i; simp [w, output, -Fin.natAdd_eq_addNat]
    · rintro ⟨w, hw, rfl⟩
      have h := (point U w).mp hw
      refine ⟨w ∘ first, h.1, (w ∘ input) ∘ Fin.natAdd n, ?_⟩
      have reconstruct : Fin.append (w ∘ first) ((w ∘ input) ∘ Fin.natAdd n) = w ∘ input := by
        funext i
        cases i using Fin.addCases <;> simp [first, input, Function.comp_def, -Fin.natAdd_eq_addNat]
      rw [reconstruct]
      exact funext h.2
  obtain ⟨_, parts, len, charts, eq⟩ := hS
  let sets (i : Fin parts.length) := parametrizedImage (parts.get i).carrier F
  have union : parametrizedImage S F = ⋃ i, sets i := by
    ext z
    simp only [sets, parametrizedImage, eq, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨U, hu, hx⟩, t, ht⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hu
      exact ⟨i, x, hx, t, ht⟩
    · rintro ⟨i, x, hx, t, ht⟩
      exact ⟨x, ⟨_, parts.get_mem i, hx⟩, t, ht⟩
  rw [union]
  apply complexity_mono_bound _ (Nat.add_le_add_left (Nat.mul_le_mul_right c len) _)
  apply complexity_iUnion_fin
  intro i
  dsimp only [sets]
  rw [image]
  exact proj k _ (bounded _ (charts _ (parts.get_mem i)))

end DimensionGrowth
