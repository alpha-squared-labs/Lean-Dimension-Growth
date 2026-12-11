/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.QuotientBoxIntersection

/-! A polynomial phase of bounded degree on a bounded constructible set,
with the constant Kummer unit, realizes the bounded-phase and descent
interfaces used by the trace formula. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def geometricPolynomialPhase (S : Set (Vec (Alg k) n)) (P : Poly (Alg k) n) : Phase k 0 n where
  domain _ := S
  value _ x := eval x P

def polynomialPhase (S : Set (Vec (Alg k) n)) (P : Poly k n) : Phase k 0 n :=
  geometricPolynomialPhase S (geometric P)

theorem polynomialPhase_definedOver (S : Set (Vec (Alg k) n)) (P : Poly k n)
    (stable : ∀ (σ : Alg k ≃ₐ[k] Alg k) x, extendVec σ.toRingHom x ∈ S ↔ x ∈ S) :
    (polynomialPhase S P).definedOver := by
  intro σ z x
  refine ⟨stable σ x,fun _ ↦ ⟨?_,(map_one σ).symm⟩⟩
  have fixed : σ.toRingHom.comp (algebraMap k (Alg k)) = algebraMap k (Alg k) :=
    RingHom.ext fun a ↦ σ.commutes a
  have calcValue := MvPolynomial.map_eval σ.toRingHom x (geometric P)
  rw [geometric,map_map,fixed] at calcValue
  exact calcValue.symm

private theorem polynomialGraph_complexity (m b d : ℕ) :
    ∃ B, ∀ (K : Type) [Field K] (S : Set (Vec K m)) (P : Poly K m),
      complexity S b → P.totalDegree ≤ d → complexity (functionGraph S (fun x ↦ eval x P)) B := by
  let B := (m+1)+b
  let D := (m+1)+(d+1)+1
  refine ⟨B+D+B*D,?_⟩
  intro K _ S P mask deg
  let J : Vec K (m+1) →ₗ[K] Vec K m := LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd 1)
  let T : Poly K (m+1) := X (Fin.last m)-rename (Fin.castAdd 1) P
  let Z : Chart K (m+1) := ⟨[T],[]⟩
  have bound : Z.bounded (d+1) := by
    refine ⟨by simp [Z],?_⟩
    intro g hg
    obtain rfl : g = T := by simpa [Z] using hg
    apply (totalDegree_sub ..).trans (max_le (by simp) _)
    exact (totalDegree_rename_le ..).trans (deg.trans (by omega))
  have eq : functionGraph S (fun x ↦ eval x P) = J ⁻¹' S ∩ Z.carrier := by
    ext x
    simp [functionGraph,J,Z,Chart.carrier,T,sub_eq_zero,eval_rename,Function.comp_def]
    intro _
    rfl
  rw [eq]
  exact (complexity_linearPullback J mask).inter (Chart.complexity_carrier bound)

private theorem polynomialRegOn {K : Type} [Field K] {m : ℕ}
    (S : Set (Vec K m)) (P : Poly K m) : regOn S (fun x ↦ eval x P) := by
  intro x _
  exact ⟨P,1,by simp,fun _ _ _ ↦ by simp⟩

/-- The bound is chosen before the field, polynomial and mask. It
controls the parameterized domain and both graphs, even for an empty domain. -/
theorem geometricPolynomialPhase_bounded (n b d : ℕ) :
    ∃ B, ∀ (k : Type) [Field k] (S : Set (Vec (Alg k) n)) (P : Poly (Alg k) n),
      complexity S b → P.totalDegree ≤ d → (geometricPolynomialPhase S P).bounded B := by
  let m := 0+n
  let U := m+b
  obtain ⟨D,graphs⟩ := polynomialGraph_complexity m U d
  refine ⟨max U D,?_⟩
  intro k _ S P mask deg
  let K := Alg k
  let J : Vec K m →ₗ[K] Vec K n := LinearMap.pi fun i ↦ LinearMap.proj (i.natAdd 0)
  let W := J ⁻¹' S
  let R := linearPullback J P
  have size : complexity W U := complexity_linearPullback J mask
  have rdeg : R.totalDegree ≤ d := (linearPullback_totalDegree_le J _).trans deg
  have v : (fun x ↦ eval (J x) P) = (fun x ↦ eval x R) :=
    funext fun x ↦ (eval_linearPullback J x _).symm
  have u : (fun _ : Vec K m ↦ (1:K)) = (fun x ↦ eval x (1 : Poly K m)) := by simp
  change complexity W _ ∧ complexity (functionGraph W (fun x ↦ eval (J x) P)) _ ∧
    complexity (functionGraph W (fun _ ↦ (1:K))) _ ∧ regOn W (fun x ↦ eval (J x) P) ∧
    regOn W (fun _ ↦ (1:K)) ∧ ∀ _ ∈ W, (1:K) ≠ 0
  rw [v,u]
  exact ⟨size.enlarge (le_max_left ..),(graphs K W R size rdeg).enlarge (le_max_right ..),
    (graphs K W 1 size (by simp)).enlarge (le_max_right ..),polynomialRegOn W R,
    polynomialRegOn W 1,fun _ _ ↦ one_ne_zero⟩

end DimensionGrowth
