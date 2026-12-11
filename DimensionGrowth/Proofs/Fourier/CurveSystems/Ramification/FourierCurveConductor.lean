/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticTwistedWildStalk
import Mathlib.Algebra.Exact.Sequence

/-! Additivity in the dévissage of the curve Euler–Poincaré formula.
On positive upper-numbering inertia only finite orbits in the middle
representation are needed. Tame inertia may still have infinite image. -/

@[expose] public noncomputable section
open Module MeasureTheory
open scoped Classical ENNReal
namespace DimensionGrowth.Fourier

variable {K G : Type*} [Field K] [CharZero K] [Group G]
variable {U V W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

private theorem invariant_preimage (ρ : Representation K G V) (τ : Representation K G W)
    (g : V →ₗ[K] W) (eg : ∀ h v, g (ρ h v) = τ h (g v)) (onto : Function.Surjective g)
    (finite : ∀ v, (Set.range fun h ↦ ρ h v).Finite) (w : τ.invariants) :
    ∃ v : ρ.invariants, g v = w.val := by
  classical
  obtain ⟨v, hv⟩ := onto w.val
  let O := (finite v).toFinset
  have mem (a) : a ∈ O ↔ ∃ h : G, ρ h v = a := Set.Finite.mem_toFinset _
  have mult (h l : G) (a : V) : ρ (h*l) a = ρ h (ρ l a) := by rw [map_mul]; rfl
  have stable (h : G) : O.image (ρ h) = O := by
    ext a
    constructor
    · intro ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨l, rfl⟩ := (mem _).mp hb
      exact (mem _).mpr ⟨h*l, mult ..⟩
    · intro ha
      obtain ⟨l, rfl⟩ := (mem _).mp ha
      exact Finset.mem_image.mpr ⟨_, (mem _).mpr ⟨h⁻¹*l,rfl⟩, by rw [←mult, mul_inv_cancel_left]⟩
  let avg := (O.card : K)⁻¹ • ∑ a ∈ O, a
  have fixed : avg ∈ ρ.invariants := by
    intro h
    change ρ h ((O.card : K)⁻¹ • ∑ a ∈ O, a) = _
    rw [map_smul, map_sum]
    have inj : Function.Injective (ρ h) := by
      intro a b eq
      simpa only [←mult, inv_mul_cancel, map_one, one_apply_eq_self] using congrArg (ρ h⁻¹) eq
    have sum : (∑ a ∈ O, ρ h a) = ∑ a ∈ O, a := by
      conv_rhs => rw [←stable h, Finset.sum_image (fun _ _ _ _ e ↦ inj e)]
    rw [sum]
  refine ⟨⟨avg, fixed⟩, ?_⟩
  have nz : (O.card : K) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨_, (mem _).mpr ⟨1,rfl⟩⟩).ne'
  have same (a) (ha : a ∈ O) : g a = w.val := by
    obtain ⟨h,rfl⟩ := (mem _).mp ha
    exact (eg h v).trans (hv ▸ w.property h)
  change g ((O.card : K)⁻¹ • ∑ a ∈ O, a) = _
  rw [map_smul, map_sum, Finset.sum_congr rfl same, Finset.sum_const, ← Nat.cast_smul_eq_nsmul K,
    smul_smul, inv_mul_cancel₀ nz, one_smul]

omit [CharZero K] in
private theorem rank_exact [FiniteDimensional K U] [FiniteDimensional K V] [FiniteDimensional K W]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (inj : Function.Injective f) (ex : Function.Exact f g)
    (onto : Function.Surjective g) : finrank K V = finrank K U + finrank K W := by
  have h := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, ex.linearMap_ker_eq, LinearMap.finrank_range_of_inj inj] at h
  omega

omit [CharZero K] in
/-- Fixed-space codimensions are additive as soon as every invariant
of the quotient lifts to an invariant of the middle representation. -/
theorem inertiaFixedCodim_exact_of_invariantLifts [FiniteDimensional K U] [FiniteDimensional K V] [FiniteDimensional K W]
    (ρ : Representation K G U) (σ : Representation K G V) (τ : Representation K G W)
    (f : U →ₗ[K] V) (g : V →ₗ[K] W)
    (ef : ∀ h u, f (ρ h u) = σ h (f u)) (eg : ∀ h v, g (σ h v) = τ h (g v))
    (inj : Function.Injective f) (ex : Function.Exact f g) (onto : Function.Surjective g)
    (I : Subgroup G) (lift : ∀ w : Representation.invariants (τ.comp I.subtype),
      ∃ v : Representation.invariants (σ.comp I.subtype), g v = w.val) :
    inertiaFixedCodim σ I = inertiaFixedCodim ρ I + inertiaFixedCodim τ I := by
  let U' := Representation.invariants (ρ.comp I.subtype)
  let V' := Representation.invariants (σ.comp I.subtype)
  let W' := Representation.invariants (τ.comp I.subtype)
  let F : U' →ₗ[K] V' := (f.comp U'.subtype).codRestrict V' fun u h ↦ (ef h u.val).symm.trans (congrArg f (u.property h))
  let L : V' →ₗ[K] W' := (g.comp V'.subtype).codRestrict W' fun v h ↦ (eg h v.val).symm.trans (congrArg g (v.property h))
  have exact' : Function.Exact F L := by
    intro a
    constructor
    · intro zero
      obtain ⟨u, hu⟩ := (ex a.val).mp (congrArg Subtype.val zero)
      have fixed : u ∈ U' := fun h ↦ inj ((ef h u).trans (by rw [hu]; exact a.property h))
      exact ⟨⟨u, fixed⟩, Subtype.ext hu⟩
    · rintro ⟨u,rfl⟩
      exact Subtype.ext ((ex (f u.val)).mpr ⟨u.val,rfl⟩)
  have sur : Function.Surjective L := by
    intro w
    obtain ⟨v, hv⟩ := lift w
    exact ⟨v, Subtype.ext hv⟩
  have h := rank_exact F L (fun a b eq ↦ Subtype.ext (inj (congrArg Subtype.val eq))) exact' sur
  change finrank K V - finrank K V' = (finrank K U - finrank K U') + (finrank K W - finrank K W')
  have := rank_exact f g inj ex onto
  have := Submodule.finrank_le U'
  have := Submodule.finrank_le W'
  omega

/-- In characteristic zero finite inertia orbits suffice to average
the lift of every invariant vector of the quotient. -/
theorem inertiaFixedCodim_exact [FiniteDimensional K U] [FiniteDimensional K V] [FiniteDimensional K W]
    (ρ : Representation K G U) (σ : Representation K G V) (τ : Representation K G W)
    (f : U →ₗ[K] V) (g : V →ₗ[K] W)
    (ef : ∀ h u, f (ρ h u) = σ h (f u)) (eg : ∀ h v, g (σ h v) = τ h (g v))
    (inj : Function.Injective f) (ex : Function.Exact f g) (onto : Function.Surjective g)
    (I : Subgroup G) (finite : ∀ v, (Set.range fun h : I ↦ σ h v).Finite) :
    inertiaFixedCodim σ I = inertiaFixedCodim ρ I + inertiaFixedCodim τ I :=
  inertiaFixedCodim_exact_of_invariantLifts ρ σ τ f g ef eg inj ex onto I
    (invariant_preimage (σ.comp I.subtype) (τ.comp I.subtype) g (fun h ↦ eg h.val) onto finite)

open EllipticArtinSchreier in
/-- Additivity of the actual upper-numbering Swan integral for a
geometric generic representation on the punctured projective line. -/
theorem upperSwan_exact {k : Type} [Field k] (O : ValuationSubring (GenericPoint k))
    {A B C : Type} [AddCommGroup A] [Module Coeff A] [FiniteDimensional Coeff A]
    [AddCommGroup B] [Module Coeff B] [FiniteDimensional Coeff B]
    [AddCommGroup C] [Module Coeff C] [FiniteDimensional Coeff C]
    (ρ : Representation Coeff (GeometricGroup k) A) (σ : Representation Coeff (GeometricGroup k) B)
    (τ : Representation Coeff (GeometricGroup k) C) (f : A →ₗ[Coeff] B) (g : B →ₗ[Coeff] C)
    (ef : ∀ h a, f (ρ h a) = σ h (f a)) (eg : ∀ h a, g (σ h a) = τ h (g a))
    (inj : Function.Injective f) (ex : Function.Exact f g) (onto : Function.Surjective g)
    (finite : ∀ t : ℝ, 0 < t → ∀ v, (Set.range fun h : upperAt (RatFunc k) O t ↦ σ h v).Finite) :
    upperSwan O σ = upperSwan O ρ + upperSwan O τ := by
  let I := fun t ↦ upperAt (RatFunc k) O t
  let R := fun {D : Type} [AddCommGroup D] [Module Coeff D] (s : Representation Coeff (GeometricGroup k) D) ↦
    (Set.Ioi (0 : ℝ)).indicator fun t ↦ (inertiaFixedCodim s (I t) : ℝ≥0∞)
  change (∫⁻ t : ℝ, R σ t) = (∫⁻ t : ℝ, R ρ t) + ∫⁻ t : ℝ, R τ t
  rw [← lintegral_add_left (upperAt_codim_measurable O ρ)]
  apply lintegral_congr
  intro t
  by_cases positive : 0 < t
  · simp only [R, Set.indicator_of_mem (Set.mem_Ioi.mpr positive), I,
      inertiaFixedCodim_exact ρ σ τ f g ef eg inj ex onto _ (finite t positive), Nat.cast_add]
  · simp [R, Set.indicator_of_notMem (fun ht ↦ positive (Set.mem_Ioi.mp ht))]

/-- The nine terms of compactly supported cohomology in degrees zero
through two give additivity of the compact Euler characteristic. -/
theorem compactEuler_exact (K : Type*) [Field K] (H : Fin 9 → Type*)
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, FiniteDimensional K (H i)]
    (d : (i : Fin 8) → H i.castSucc →ₗ[K] H i.succ) (inj : Function.Injective (d 0))
    (ex : ∀ i : Fin 7, Function.Exact (d i.castSucc) (d i.succ))
    (onto : Function.Surjective (d (Fin.last 7))) :
    (finrank K (H 1) : ℤ) - finrank K (H 4) + finrank K (H 7) =
      ((finrank K (H 0) : ℤ) - finrank K (H 3) + finrank K (H 6)) +
      ((finrank K (H 2) : ℤ) - finrank K (H 5) + finrank K (H 8)) := by
  have h := sum_neg_one_pow_finrank_eq_zero_of_exact (n := 7) (k := K) H d inj ex onto
  norm_num [Fin.sum_univ_succ] at h
  change (finrank K (H 0) : ℤ) + (-↑(finrank K (H 1)) + (↑(finrank K (H 2)) +
    (-↑(finrank K (H 3)) + (↑(finrank K (H 4)) + (-↑(finrank K (H 5)) +
    (↑(finrank K (H 6)) + (-↑(finrank K (H 7)) + ↑(finrank K (H 8))))))))) = 0 at h
  linarith

variable (E : EtaleData) {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}

/-- The equality for one curve system in the fourth clause of FOURIER. -/
def CurveFormula (L : E.curveSystem k P) : Prop :=
  (E.curveCompactRank L 0 : ℤ) - E.curveCompactRank L 1 + E.curveCompactRank L 2 =
    (E.curveRank L : ℤ) * (2-P.card) - ∑ x : P, (E.swan L x : ℤ)

open EllipticArtinSchreier in
/-- Dévissage on the shared étale realization. The stalk sequence,
the nine compact cohomology groups, and the upper-numbering Swan
integrals are compared with the fields of that very realization. -/
theorem curveFormula_of_geometricSequence (L : Fin 3 → E.curveSystem k P)
    (V : Fin 3 → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module Coeff (V i)]
    [∀ i, FiniteDimensional Coeff (V i)] (ρ : (i : Fin 3) → Representation Coeff (GeometricGroup (Alg k)) (V i))
    (f : V 0 →ₗ[Coeff] V 1) (g : V 1 →ₗ[Coeff] V 2)
    (ef : ∀ h u, f (ρ 0 h u) = ρ 1 h (f u)) (eg : ∀ h v, g (ρ 1 h v) = ρ 2 h (g v))
    (inj : Function.Injective f) (ex : Function.Exact f g) (onto : Function.Surjective g)
    (O : P → ValuationSubring (GenericPoint (Alg k)))
    (finite : ∀ x, ∀ t : ℝ, 0 < t → ∀ v, (Set.range fun h : upperAt (RatFunc (Alg k)) (O x) t ↦ ρ 1 h v).Finite)
    (rank : ∀ i, E.curveRank (L i) = finrank Coeff (V i))
    (swan : ∀ i x, (E.swan (L i) x : ℝ≥0∞) = upperSwan (O x) (ρ i))
    (H : Fin 9 → Type) [∀ i, AddCommGroup (H i)] [∀ i, Module Coeff (H i)] [∀ i, FiniteDimensional Coeff (H i)]
    (d : (i : Fin 8) → H i.castSucc →ₗ[Coeff] H i.succ) (first : Function.Injective (d 0))
    (exactH : ∀ i : Fin 7, Function.Exact (d i.castSucc) (d i.succ))
    (last : Function.Surjective (d (Fin.last 7)))
    (compact : ∀ (i j : Fin 3), E.curveCompactRank (L i) j =
      finrank Coeff (H ⟨3*j.val+i.val, by have := i.isLt; have := j.isLt; omega⟩))
    (left : CurveFormula E (L 0)) (right : CurveFormula E (L 2)) : CurveFormula E (L 1) := by
  have ranks : E.curveRank (L 1) = E.curveRank (L 0) + E.curveRank (L 2) := by
    simpa only [rank] using rank_exact f g inj ex onto
  have conductors (x : P) : E.swan (L 1) x = E.swan (L 0) x + E.swan (L 2) x := by
    have h := upperSwan_exact (O x) (ρ 0) (ρ 1) (ρ 2) f g ef eg inj ex onto (finite x)
    rw [← swan, ← swan, ← swan] at h
    exact_mod_cast h
  have χ := compactEuler_exact Coeff H d first exactH last
  have agree (i j : Fin 3) := (compact i j).symm
  rw [show finrank Coeff (H 1) = _ from agree 1 0, show finrank Coeff (H 4) = _ from agree 1 1,
    show finrank Coeff (H 7) = _ from agree 1 2, show finrank Coeff (H 0) = _ from agree 0 0,
    show finrank Coeff (H 3) = _ from agree 0 1, show finrank Coeff (H 6) = _ from agree 0 2,
    show finrank Coeff (H 2) = _ from agree 2 0, show finrank Coeff (H 5) = _ from agree 2 1,
    show finrank Coeff (H 8) = _ from agree 2 2] at χ
  unfold CurveFormula at left right ⊢
  change (E.curveCompactRank (L 1) 0 : ℤ) - E.curveCompactRank (L 1) 1 + E.curveCompactRank (L 1) 2 =
    ((E.curveCompactRank (L 0) 0 : ℤ) - E.curveCompactRank (L 0) 1 + E.curveCompactRank (L 0) 2) +
    ((E.curveCompactRank (L 2) 0 : ℤ) - E.curveCompactRank (L 2) 1 + E.curveCompactRank (L 2) 2) at χ
  rw [χ, left, right, ranks]
  simp only [conductors, Nat.cast_add, Finset.sum_add_distrib]
  ring

end DimensionGrowth.Fourier
