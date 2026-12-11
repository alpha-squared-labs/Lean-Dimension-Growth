/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.BoundedPolynomialLocus
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointLocallyClosed

/-! Ground points of a Galois-stable constructible set are covered by
uniformly bounded, Galois-stable locally closed subsets of that same set. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth
namespace EndpointOrthogonality
variable {k : Type} [Field k] {n : ℕ}
local notation "Ω" => Alg k
local notation "Γ" => Ω ≃ₐ[k] Ω

def galoisOrbitEquations (P : Set (Poly Ω n)) : Set (Poly Ω n) :=
  {q | ∃ (σ : Γ) (p : Poly Ω n), p ∈ P ∧ q = MvPolynomial.map σ.toRingHom p}

def galoisOrbitZero (P : Set (Poly Ω n)) : Set (Vec Ω n) :=
  {x | ∀ p ∈ galoisOrbitEquations P, eval x p = 0}

private theorem orbitZero_mem (P : Set (Poly Ω n)) (x : Vec Ω n) :
    x ∈ galoisOrbitZero P ↔ ∀ (σ : Γ) p, p ∈ P → eval (extendVec σ.toRingHom x) p = 0 := by
  have transfer (σ : Γ) (p : Poly Ω n) :
      σ (eval x (MvPolynomial.map σ.symm.toRingHom p)) = eval (extendVec σ.toRingHom x) p := by
    have h := MvPolynomial.map_eval σ.toRingHom x (MvPolynomial.map σ.symm.toRingHom p)
    rw [map_map,show σ.toRingHom.comp σ.symm.toRingHom = RingHom.id Ω from RingHom.ext fun a ↦ σ.apply_symm_apply a,
      MvPolynomial.map_id] at h
    exact h
  constructor
  · intro van σ p hp
    rw [← transfer]
    exact (congrArg σ (van _ ⟨σ.symm,p,hp,rfl⟩)).trans (map_zero σ)
  · rintro all _ ⟨σ,p,hp,rfl⟩
    exact σ.symm.injective (((transfer σ.symm p).trans (all σ.symm p hp)).trans (map_zero σ.symm).symm)

private theorem orbitZero_stable (P : Set (Poly Ω n)) (τ : Γ) (x : Vec Ω n) :
    extendVec τ.toRingHom x ∈ galoisOrbitZero P ↔ x ∈ galoisOrbitZero P := by
  rw [orbitZero_mem,orbitZero_mem]
  constructor
  · intro van σ p hp
    have eq : extendVec (τ.symm.trans σ).toRingHom (extendVec τ.toRingHom x) = extendVec σ.toRingHom x :=
      funext fun i ↦ congrArg σ (τ.symm_apply_apply (x i))
    exact eq ▸ van (τ.symm.trans σ) p hp
  · intro van σ p hp
    exact van (τ.trans σ) p hp

private theorem orbitZero_algebraic (P : Set (Poly Ω n)) : algebraicSet (galoisOrbitZero P) :=
  Set.Subset.antisymm (fun _ hx p hp ↦ hx p (fun _ hy ↦ hy p hp)) (zeroLocus_vanishingIdeal_le _)

private theorem orbitZero_complexity (n d : ℕ) : ∃ b, ∀ (k : Type) [Field k] (P : Set (Poly (Alg k) n)),
    (∀ p ∈ P, p.totalDegree ≤ d) → complexity (galoisOrbitZero P) b := by
  obtain ⟨b,bound⟩ := boundedPolynomialLocus_complexity n d
  refine ⟨b,fun k _ P deg ↦ bound _ _ ?_⟩
  rintro _ ⟨σ,p,hp,rfl⟩
  exact (Finset.sup_mono (support_map_subset _ _)).trans (deg p hp)

private theorem product_degree (P : List (Poly Ω n)) (d : ℕ) (deg : ∀ p ∈ P, p.totalDegree ≤ d) :
    P.prod.totalDegree ≤ P.length*d := by
  induction P with
  | nil => simp
  | cons p P ih =>
    rw [List.prod_cons,List.length_cons,Nat.succ_mul]
    exact (totalDegree_mul ..).trans (by
      have := ih fun q hq ↦ deg q (.tail _ hq)
      have := deg p (.head _)
      omega)

private theorem eval_product_ne_zero (P : List (Poly Ω n)) (x : Vec Ω n) :
    eval x P.prod ≠ 0 ↔ ∀ p ∈ P, eval x p ≠ 0 := by
  induction P with
  | nil => simp
  | cons p P ih => simp [ih]

/-- Each chart contributes one locally closed Galois-stable piece. All
conjugate equations must vanish and at least one conjugate of the product
of the inequations must be nonzero. -/
def chartPiece (C : Chart Ω n) : Set (Vec Ω n) :=
  galoisOrbitZero {p | p ∈ C.equations} \ galoisOrbitZero {C.inequations.prod}

theorem chartPiece_locallyClosed (C : Chart Ω n) : LocallyClosedMask (chartPiece C) :=
  ⟨_,_,orbitZero_algebraic _,orbitZero_algebraic _,rfl⟩

theorem chartPiece_stable (C : Chart Ω n) (σ : Γ) (x : Vec Ω n) :
    extendVec σ.toRingHom x ∈ chartPiece C ↔ x ∈ chartPiece C := by
  simp only [chartPiece,Set.mem_sdiff,orbitZero_stable]

theorem chartPiece_subset {S : Set (Vec Ω n)} (C : Chart Ω n) (inside : C.carrier ⊆ S)
    (stable : ∀ (σ : Γ) x, extendVec σ.toRingHom x ∈ S ↔ x ∈ S) : chartPiece C ⊆ S := by
  rintro x ⟨yes,no⟩
  rw [orbitZero_mem] at yes no
  by_contra off
  apply no
  intro σ p hp
  obtain rfl : p = C.inequations.prod := hp
  by_contra nz
  exact off ((stable σ x).mp (inside ⟨yes σ,(eval_product_ne_zero _ _).mp nz⟩))

theorem chartPiece_ground_mem (C : Chart Ω n) (x : Vec k n) (mem : geomGrid C.carrier x) :
    geomGrid (chartPiece C) x := by
  let z := extendVec (algebraMap k Ω) x
  have fixed (σ : Γ) : extendVec σ.toRingHom z = z := funext fun i ↦ σ.commutes (x i)
  refine ⟨(orbitZero_mem _ z).mpr ?_,?_⟩
  · intro σ p hp
    rw [fixed]
    exact mem.1 p hp
  · intro van
    have all := (orbitZero_mem _ z).mp van (AlgEquiv.refl (R := k) (A₁ := Ω)) _ (Set.mem_singleton _)
    rw [fixed] at all
    exact (eval_product_ne_zero _ _).mpr mem.2 all

theorem chartPiece_complexity (n b : ℕ) : ∃ B, ∀ (k : Type) [Field k] (C : Chart (Alg k) n),
    C.bounded b → complexity (chartPiece C) B := by
  obtain ⟨A,eqs⟩ := orbitZero_complexity n b
  obtain ⟨D,den⟩ := orbitZero_complexity n (b*b)
  obtain ⟨U,compl⟩ := constructibleComplement_bound n D
  refine ⟨A+U+A*U,?_⟩
  intro k _ C bounded
  have equations := eqs k {p | p ∈ C.equations} (fun p hp ↦ bounded.2 p (List.mem_append_left _ hp))
  have denom := den k {C.inequations.prod} (by
    rintro p (rfl : p = C.inequations.prod)
    apply (product_degree _ b (fun q hq ↦ bounded.2 q (List.mem_append_right _ hq))).trans
    exact Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans bounded.1))
  exact equations.inter (compl _ _ denom)

/-- The number of pieces and their complexity are fixed before choosing the
field or the mask. The pieces lie inside the geometric set and cover all
of its ground points. -/
theorem stableLocallyClosedCover (n b : ℕ) : ∃ B, ∀ (k : Type) [Field k] (S : Set (Vec (Alg k) n)),
    complexity S b → (∀ (σ : Alg k ≃ₐ[k] Alg k) x, extendVec σ.toRingHom x ∈ S ↔ x ∈ S) →
    ∃ (r : ℕ) (U : Fin r → Set (Vec (Alg k) n)), r ≤ b ∧
      (∀ i, U i ⊆ S ∧ LocallyClosedMask (U i) ∧ complexity (U i) B ∧
        ∀ (σ : Alg k ≃ₐ[k] Alg k) x, extendVec σ.toRingHom x ∈ U i ↔ x ∈ U i) ∧
      ∀ x : Vec k n, geomGrid S x ↔ ∃ i, geomGrid (U i) x := by
  obtain ⟨B,budget⟩ := chartPiece_complexity n b
  refine ⟨B,?_⟩
  rintro k _ S ⟨_,charts,len,bounded,presentation⟩ stable
  have sub (i : Fin charts.length) : (charts.get i).carrier ⊆ S := fun x hx ↦
    presentation ▸ (show ∃ C ∈ charts, x ∈ C.carrier from ⟨_,charts.get_mem i,hx⟩)
  refine ⟨charts.length,fun i ↦ chartPiece (charts.get i),len,
    fun i ↦ ⟨chartPiece_subset _ (sub i) stable,chartPiece_locallyClosed _,
      budget k _ (bounded _ (charts.get_mem i)),chartPiece_stable _⟩,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨C,mem,hC⟩ : ∃ C ∈ charts, geomGrid C.carrier x := by
      rw [presentation] at hx
      exact hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact ⟨i,chartPiece_ground_mem _ x hC⟩
  · rintro ⟨i,hi⟩
    exact chartPiece_subset _ (sub i) stable hi

end EndpointOrthogonality
end DimensionGrowth
