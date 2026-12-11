/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroRankOneConicRows
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree

/-! Polynomial parameter spaces for the original finite-field grid.
Replacing the pivot frequency by the ratio twist is inverted after
multiplication by the nonzero pivot coordinate of the displacement. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] {m n a : ℕ}

/-- Over a bounded family H, adjoining a linear combination of a
polynomial vectors increases dimension by at most a. All parameters are
chosen in the residue field before embedding into the geometric support. -/
theorem quadricConic_parametrized_support (m n a b d : ℕ) :
    ∃ L, ∀ (k : Type) [Field k] (H : Set (Vec (Alg k) m))
      (E : Fin a → Fin n → Poly k m) (s : ℕ),
      complexity H b → affineDim H≤s → (∀ j i, (E j i).totalDegree≤d) →
      ∃ T : Set (Vec (Alg k) (m+n)), complexity T L ∧ affineDim T ≤ ↑(s+a) ∧
        ∀ (h : Vec k m) (w : Vec k n), geomGrid H h →
          (∃ t : Vec k a, ∀ i, w i=∑ j, t j*eval h (E j i)) → geomGrid T (Fin.append h w) := by
  obtain ⟨L,images⟩ := parametrizedImage_complexity m a (m+n) b (d+1)
  refine ⟨L,?_⟩
  intro k _ H E s cH dim deg
  let ι := algebraMap k (Alg k)
  let F (i : Fin n) : Poly (Alg k) (m+a) :=
    ∑ j, X (j.natAdd m)*rename (Fin.castAdd a) (geometric (E j i))
  let P := Fin.append (fun i : Fin m ↦ (X (i.castAdd a) : Poly (Alg k) (m+a))) F
  let T := parametrizedImage H P
  have bound (j : Fin (m+n)) : (P j).totalDegree≤d+1 := by
    cases j using Fin.addCases with
    | left i => simp [P]
    | right i =>
      rw [show P (i.natAdd m)=F i from Fin.append_right ..]
      refine totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul ..).trans ?_
      have ext : (geometric (E j i)).totalDegree≤d := by
        change (MvPolynomial.map ι (E j i)).totalDegree≤d
        simpa only [totalDegree,support_map_of_injective _ ι.injective] using deg j i
      have r := (totalDegree_rename_le (Fin.castAdd a) (geometric (E j i))).trans ext
      rw [totalDegree_X]
      omega
  refine ⟨T,images (Alg k) H P cH bound,
    (parametrizedImage_dimension H P).trans (by rw [Nat.cast_add]; exact add_le_add_left dim _),?_⟩
  intro h w inH wit
  obtain ⟨t,hit⟩ := wit
  let he := extendVec ι h
  let te := extendVec ι t
  refine ⟨he,inH,te,funext fun i ↦ ?_⟩
  cases i using Fin.addCases with
  | left i =>
    change eval (Fin.append he te) (P (i.castAdd n))=ι (Fin.append h w (i.castAdd n))
    rw [show P (i.castAdd n)=X (i.castAdd a) from Fin.append_left ..,eval_X,Fin.append_left,Fin.append_left]
    rfl
  | right i =>
    change eval (Fin.append he te) (P (i.natAdd m))=ι (Fin.append h w (i.natAdd m))
    rw [show P (i.natAdd m)=F i from Fin.append_right ..,Fin.append_right,hit,map_sum]
    simp only [map_sum,map_mul,eval_X,eval_rename,
      show Fin.append he te ∘ Fin.castAdd a=he from funext fun j ↦ Fin.append_left ..]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.append_right,show eval he (geometric (E j i))=ι (eval h (E j i)) from (MvPolynomial.map_eval ..).symm]
    rfl

/-- The y-coordinate on the frequency side records w·h. The remaining
frequencies stay in their original coordinates. -/
def quadricConicFrequency {n : ℕ} (y : Fin n) (h w : Vec k n) : Vec k n :=
  Function.update w y (dot w h)

def quadricConicFrequencyLift (y : Fin n) (E : Fin n → Poly k n) (i : Fin n) : Poly k n :=
  X y*E i + if i=y then E y-∑ j, E j*X j else 0

theorem quadricConic_lift_degree (y : Fin n) (E : Fin n → Poly k n) {d : ℕ}
    (deg : ∀ i, (E i).totalDegree≤d) (i : Fin n) :
    (quadricConicFrequencyLift y E i).totalDegree ≤ d+1 := by
  have product (i j : Fin n) : (E i*X j).totalDegree≤d+1 :=
    (totalDegree_mul ..).trans (by rw [totalDegree_X]; exact Nat.add_le_add_right (deg _) _)
  have sum := totalDegree_finsetSum_le (s:=Finset.univ) (fun j _ ↦ product j j)
  apply (totalDegree_add ..).trans (max_le ?_ ?_)
  · rw [mul_comm]
    exact product i y
  · by_cases eq : i=y
    · simp only [eq,ite_true]
      exact (totalDegree_sub ..).trans (max_le ((deg y).trans (by omega)) sum)
    · simp [eq]

/-- Inverting the frequency coordinate change on h_y ≠ 0 leaves the
scalar parameters free. The image can be described by polynomials with
the change of variables t_j ↦ t_j/h_y. -/
theorem quadricConic_lift_frequency (y : Fin n) (h w : Vec k n) (hy : h y≠0)
    (E : Fin a → Fin n → Poly k n) (t : Vec k a)
    (freq : ∀ i, quadricConicFrequency y h w i=∑ j, t j*eval h (E j i)) :
    ∀ i, w i=∑ j, (t j/h y)*eval h (quadricConicFrequencyLift y (E j) i) := by
  let q := quadricConicFrequency y h w
  have same (i : Fin n) : q i=w i+(if i=y then dot w h-w y else 0) := by
    by_cases eq : i=y <;> simp [q,quadricConicFrequency,eq]
  have dotQ : dot q h=dot w h+(dot w h-w y)*h y := by
    simp only [dot,same,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have weight (i : Fin n) : h y * ∑ j, (t j/h y)*eval h (quadricConicFrequencyLift y (E j) i) =
      h y*q i+(if i=y then q y-dot q h else 0) := by
    have direct : h y * ∑ j, (t j/h y)*eval h (quadricConicFrequencyLift y (E j) i) =
        ∑ j, t j*eval h (quadricConicFrequencyLift y (E j) i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      field_simp [hy]
    rw [direct]
    by_cases eq : i=y
    · subst i
      simp only [quadricConicFrequencyLift,ite_true,map_add,map_mul,eval_X,map_sub,map_sum,
        mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
      have pair : (∑ j, t j*(h y*eval h (E j y)))=h y*q y := by
        rw [show q y=∑ j,t j*eval h (E j y) from freq y,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [pair,←show q y=∑ j,t j*eval h (E j y) from freq y]
      congr 2
      rw [Finset.sum_comm]
      change (∑ i, ∑ j, t j*(eval h (E j i)*h i))=∑ i, q i*h i
      apply Finset.sum_congr rfl
      intro i _
      rw [show q i=∑ j,t j*eval h (E j i) from freq i,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [quadricConicFrequencyLift,ite_eq_right eq,add_zero,map_mul,eval_X]
      rw [show q i=∑ j,t j*eval h (E j i) from freq i,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  intro i
  apply mul_left_cancel₀ hy
  rw [weight]
  by_cases eq : i=y
  · subst i
    rw [ite_eq_left rfl,dotQ,show q y=dot w h from Function.update_self ..]
    ring
  · simp only [ite_eq_right eq,add_zero,same]

theorem quadricConic_lifted_support (n a b d : ℕ) :
    ∃ L, ∀ (k : Type) [Field k] (H : Set (Vec (Alg k) n)) (y : Fin n)
      (E : Fin a → Fin n → Poly k n) (s : ℕ),
      complexity H b → affineDim H≤s → (∀ j i, (E j i).totalDegree≤d) →
      ∃ T : Set (Vec (Alg k) (n+n)), complexity T L ∧ affineDim T ≤ ↑(s+a) ∧
        ∀ (h w : Vec k n), geomGrid H h → h y≠0 →
          (∃ t : Vec k a, ∀ i, quadricConicFrequency y h w i=∑ j, t j*eval h (E j i)) →
            geomGrid T (Fin.append h w) := by
  obtain ⟨L,images⟩ := quadricConic_parametrized_support n n a b (d+1)
  refine ⟨L,?_⟩
  intro k _ H y E s cH dim deg
  obtain ⟨T,cT,dt,on⟩ := images k H (fun j ↦ quadricConicFrequencyLift y (E j)) s cH dim
    (fun j ↦ quadricConic_lift_degree y (E j) (deg j))
  refine ⟨T,cT,dt,?_⟩
  rintro h w hH hy ⟨t,eq⟩
  exact on h w hH ⟨fun j ↦ t j/h y,quadricConic_lift_frequency y h w hy E t eq⟩

end DimensionGrowth
