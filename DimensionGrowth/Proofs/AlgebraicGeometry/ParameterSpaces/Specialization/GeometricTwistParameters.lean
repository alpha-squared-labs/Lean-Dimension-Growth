/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
public import DimensionGrowth.Proofs.Algebra.Polynomials.FactorSpecialization
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry

/-! A polynomial with geometric coefficients can enter a Fourier twist
as a geometric point of a family over the original finite field. Its
coefficients are extra base parameters, leaving the dual frequencies fixed. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.Twists

abbrev phaseCoefficientCount (s d : ℕ) := Fintype.card (AffineTerms s d)

def polynomialParameters {K : Type} [Field K] {s : ℕ} (d : ℕ) (P : Poly K s) :
    Vec K (phaseCoefficientCount s d) :=
  fun i ↦ P.coeff (((Fintype.equivFin (AffineTerms s d)).symm i).val)

def dropCoefficients (N p n : ℕ) : Fin (p+n) → Fin ((N+p)+n) :=
  Fin.addCases (fun i ↦ (i.natAdd N).castAdd n) (Fin.natAdd (N+p))

private theorem dropCoefficients_read {K : Type} {N p n : ℕ} (c : Vec K N) (z : Vec K p) (x : Vec K n) :
    Fin.append (Fin.append c z) x ∘ dropCoefficients N p n = Fin.append z x := by
  funext i
  cases i using Fin.addCases <;> simp [dropCoefficients,-Fin.natAdd_eq_addNat]

def universalTwistPhase (k : Type) [Field k] (p n d : ℕ) :
    Poly k ((phaseCoefficientCount (p+n) d + p)+n) :=
  let N := phaseCoefficientCount (p+n) d
  let e := Fintype.equivFin (AffineTerms (p+n) d)
  ∑ i : AffineTerms (p+n) d, X (((e i).castAdd p).castAdd n) *
    rename (dropCoefficients N p n) (monomial i.val (1:k))

private theorem universalTwistPhase_degree (k : Type) [Field k] (p n d : ℕ) :
    (universalTwistPhase k p n d).totalDegree ≤ d+1 := by
  apply totalDegree_finsetSum_le
  intro i _
  have di := Nat.le_of_lt_succ (mem_jetExponents.mp i.property)
  exact (totalDegree_mul ..).trans ((Nat.add_le_add (totalDegree_X ..).le
    ((totalDegree_rename_le ..).trans ((totalDegree_monomial_le ..).trans di))).trans (Nat.add_comm ..).le)

private theorem universalTwistPhase_eval {k K : Type} [Field k] [Field K] (ρ : k →+* K)
    {p n d : ℕ} (P : Poly K (p+n)) (degree : P.totalDegree≤d) (z : Vec K p) (x : Vec K n) :
    eval (Fin.append (Fin.append (polynomialParameters d P) z) x) (map ρ (universalTwistPhase k p n d)) =
      eval (Fin.append z x) P := by
  calc
    _ = eval (Fin.append z x) (affineFromCoefficients (fun i : AffineTerms (p+n) d ↦ P.coeff i.val)) := by
      simp [universalTwistPhase,map_rename,eval_rename,dropCoefficients_read,polynomialParameters,
        affineFromCoefficients,eval_monomial,-Fin.natAdd_eq_addNat]
    _ = _ := congrArg (eval (Fin.append z x)) (affineFromCoefficients_recover P degree)

/-- Retain the incidence and all Fourier outputs. Only the untwisted
polynomial phase is allowed to vary in its coefficient space. -/
def withPhaseParameters {k : Type} [Field k] {p n m : ℕ} (T : Twists k p n m) (d : ℕ) :
    Twists k (phaseCoefficientCount (p+n) d + p) n m where
  domain z := T.domain (back z)
  phase := universalTwistPhase k p n d
  outputs i := rename (dropCoefficients _ p n) (T.outputs i)

theorem withPhaseParameters_outputs {k : Type} [Field k] {p n m : ℕ} (T : Twists k p n m) (d : ℕ)
    (c : Vec (Alg k) (phaseCoefficientCount (p+n) d)) (z : Vec (Alg k) p) (x : Vec (Alg k) n) :
    (T.withPhaseParameters d).D (Fin.append c z) x = T.D z x := by
  funext i
  simp only [D,withPhaseParameters,geometric,map_rename,eval_rename,dropCoefficients_read]

theorem withPhaseParameters_value {k : Type} [Field k] {p n m d : ℕ} (T : Twists k p n m)
    (P : Poly (Alg k) (p+n)) (degree : P.totalDegree≤d) (z : Vec (Alg k) p)
    (w : Vec (Alg k) m) (x : Vec (Alg k) n) :
    (T.withPhaseParameters d).family.value (Fin.append (Fin.append (polynomialParameters d P) z) w) x =
      eval (Fin.append z x) P + dot w (T.D z x) := by
  let c := polynomialParameters d P
  have head : front (n:=m) (Fin.append (Fin.append c z) w) = Fin.append c z := funext (Fin.append_left (Fin.append c z) w)
  have tail : back (m:=phaseCoefficientCount (p+n) d+p) (Fin.append (Fin.append c z) w) = w := funext (Fin.append_right (Fin.append c z) w)
  change eval (Fin.append (front (Fin.append (Fin.append c z) w)) x) _ +
    dot (back (Fin.append (Fin.append c z) w)) ((T.withPhaseParameters d).D _ x) = _
  rw [head,tail,T.withPhaseParameters_outputs]
  exact congrArg (· + dot w (T.D z x)) (universalTwistPhase_eval _ P degree z x)

theorem withPhaseParameters_size (p n m b d : ℕ) :
    ∃ B, ∀ (k : Type) [Field k] (T : Twists k p n m), T.size b → (T.withPhaseParameters d).size B := by
  let N := phaseCoefficientCount (p+n) d
  let ar := (N+p)+n
  let bound := ar+(p+n+b)
  obtain ⟨B,size⟩ := polynomialTwists_size (N+p) n m bound (max (d+1) b)
  refine ⟨B,?_⟩
  intro k _ T old
  let K := Alg k
  let J := LinearMap.funLeft K K (dropCoefficients N p n)
  let L : Vec K (p+n) →ₗ[K] Vec K ((p+m)+n) := LinearMap.pi
    (Fin.addCases (Fin.addCases (fun i ↦ LinearMap.proj (i.castAdd n)) (fun _ ↦ 0)) (fun i ↦ LinearMap.proj (i.natAdd p)))
  have orig : joint T.domain = L ⁻¹' joint T.family.domain := by
    ext y
    change back y ∈ T.domain (front y) ↔ back (L y) ∈ T.domain (front (n:=m) (front (n:=n) (L y)))
    have tail : back (m:=p+m) (L y) = back (m:=p) y := by funext i; simp [L,back,-Fin.natAdd_eq_addNat]
    have head : front (n:=m) (front (n:=n) (L y)) = front (n:=n) y := by funext i; simp [L,front]
    rw [tail,head]
  have full : joint (T.withPhaseParameters d).domain = J ⁻¹' joint T.domain := by
    ext y
    have tail : back (m:=p) (J y) = back (m:=N+p) y := by funext i; simp [J,dropCoefficients,back,-Fin.natAdd_eq_addNat]
    have head : front (n:=n) (J y) = back (m:=N) (front (n:=n) y) := by funext i; simp [J,dropCoefficients,front,back]
    change back y ∈ T.domain (back (front y)) ↔ back (J y) ∈ T.domain (front (J y))
    rw [tail,head]
  apply size k _ rfl
  · rw [full,orig]
    exact complexity_linearPullback J (complexity_linearPullback L old.2.2.2.1.1)
  · exact (universalTwistPhase_degree k p n d).trans (le_max_left ..)
  · exact fun i ↦ (totalDegree_rename_le ..).trans ((old.2.1 i).trans (le_max_right ..))
  · intro σ z x
    let y := back (m:=N) z
    have g := (old.2.2.2.2 σ (Fin.append y (0 : Vec K m)) x).1
    have head : front (n:=m) (Fin.append y (0 : Vec K m)) = y := funext (Fin.append_left _ _)
    have mapped : front (n:=m) (extendVec σ.toRingHom (Fin.append y (0 : Vec K m))) =
        extendVec σ.toRingHom y := funext fun i ↦ congrArg σ (Fin.append_left ..)
    change extendVec σ.toRingHom x ∈ T.domain (front (extendVec σ.toRingHom (Fin.append y (0 : Vec K m)))) ↔ x ∈ T.domain (front (Fin.append y (0 : Vec K m))) at g
    rw [mapped,head] at g
    exact g

theorem withPhaseParameters_finiteFibres {k : Type} [Field k] {p n m : ℕ} (T : Twists k p n m)
    (d : ℕ) (finite : T.finiteFibres) : (T.withPhaseParameters d).finiteFibres := by
  intro z y
  obtain ⟨⟨c,v⟩,rfl⟩ := (Fin.appendEquiv (α:=Alg k) (phaseCoefficientCount (p+n) d) p).surjective z
  change (T.domain (back (Fin.append c v)) ∩ ((T.withPhaseParameters d).D (Fin.append c v)) ⁻¹' {y}).Finite
  rw [show back (Fin.append c v) = v from funext (Fin.append_right c v),
    show (T.withPhaseParameters d).D (Fin.append c v) = T.D v from funext (T.withPhaseParameters_outputs d c v)]
  exact finite v y

end DimensionGrowth.Twists
