/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityNullaryProgressionTrace
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricCompactRanks

/-! A numerical route to `Claim.nonsplitOrthogonality` using eventual trace growth in the
Frobenius residue class of the original field. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth
open EndpointOrthogonality EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem scalarDomain_infinite_of_nonempty {k : Type} [Field k] {n f t : ℕ}
    (E : Endpoint k n f t) (h : Vec k n) (pair : Bool) (hit : (E.originalScalarDomain h pair).Nonempty) :
    (E.originalScalarDomain h pair).Infinite := by
  obtain ⟨x,hx⟩ := hit
  let b := front (n:=n) x 0
  let r := front (n:=n) x 1
  let u := back (m:=2) x
  have valid : scalars pair b r := hx.1
  let line (a : Alg k) : Vec (Alg k) (2+n) := Fin.append ![a*b,a*r] u
  apply Set.infinite_of_injOn_mapsTo (s:=({0}:Set (Alg k))ᶜ) (f:=line) _ _ (Set.finite_singleton 0).infinite_compl
  · intro a _ a' _ eq
    have P := congrFun eq ((0:Fin 2).castAdd n)
    change Fin.append ![a*b,a*r] u ((0:Fin 2).castAdd n)=Fin.append ![a'*b,a'*r] u ((0:Fin 2).castAdd n) at P
    rw [Fin.append_left,Fin.append_left] at P
    exact mul_right_cancel₀ valid.1 P
  · intro a ha
    have na : a≠0 := ha
    have scale : scalars pair (a*b) (a*r) := by
      cases pair
      · exact ⟨mul_ne_zero na valid.1,by rw [show r=0 from valid.2,mul_zero]; rfl⟩
      · exact ⟨mul_ne_zero na valid.1,mul_ne_zero na valid.2.1,by rw [←mul_add]; exact mul_ne_zero na valid.2.2⟩
    have head : front (n:=n) (line a) = ![a*b,a*r] := funext (fun _ ↦ Fin.append_left ..)
    have tail : back (m:=2) (line a) = u := funext (fun _ ↦ Fin.append_right ..)
    change scalars pair _ _ ∧ back (m:=2) (line a) ∈ _ ∧ _
    rw [head,tail]
    exact ⟨scale,hx.2⟩

/-- The prefactor, step and starting index may depend on this individual
endpoint and character. The traces use the original ground-field phase. -/
def Endpoint.HasProgressionTraceBound {k : Type} [Field k] [Fintype k] {n f t : ℕ}
    (E : Endpoint k n f t) (ψ : AddChar k ℂ) (h l : Vec k n) (pair : Bool) (u : ℕ) : Prop :=
  ∃ (m N : ℕ) (D : ℝ), 0 < m ∧ 0≤D ∧ ∀ v ≥ N,
    ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [FiniteDimensional k L] (j : L →ₐ[k] Alg k),
      Module.finrank k L=m*v+1 → ‖extensionSum (E.originalScalarPhase h l pair) j ψ 0‖ ≤
        D*(residueSize k^((f:ℝ)+(u:ℝ)/2))^(m*v+1)

/-- Uniform BETTI removes all endpoint-dependent prefactors from the
eventual progression estimate. This criterion permits cancellation between
degrees even when the high original compact groups do not vanish. -/
theorem nonsplitOrthogonality_at_progressionEndpoints (base : EtaleData) (ι : Coeff →+* ℂ)
    (betti : Claim.uniformBetti (base.withGeometricRanks ι)) (b : ℕ) :
    ∃ (p₀ : ℕ) (C : ℝ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (n f t : ℕ) (E : Endpoint k n f t), n ≤ b → complexity E.openSet b →
      ∀ (ψ : AddChar k ℂ) (h l : Vec k n) (pair : Bool) (u : ℕ), ψ≠1 →
        E.HasProgressionTraceBound ψ h l pair u →
        ‖E.original ψ h l pair‖ ≤ C*residueSize k^((f:ℝ)-(if pair then 2 else 1)+u/2) := by
  classical
  choose B bounded using fun n ↦ Endpoint.originalScalarPhase_bounded n b
  let cap := (Finset.range (b+1)).sup B
  obtain ⟨C,p₀,estimate⟩ := betti cap
  refine ⟨max 2 p₀,(C+1:ℕ),by positivity,?_⟩
  intro k _ _ good n f t E arity mask ψ h l pair u nt progression
  let S := E.originalScalarDomain h pair
  let P := E.originalScalarPolynomial h l
  let A := E.originalScalarPhase h l pair
  have odd : ringChar k≠2 := ne_of_gt ((le_max_left 2 p₀).trans_lt good)
  have le : B n ≤ cap := Finset.le_sup (f:=B) (Finset.mem_range.mpr (by omega : n<b+1))
  obtain ⟨D,V,U,rest⟩ := bounded n k f t E h l pair mask
  have size : A.bounded cap := ⟨D.enlarge le,V.enlarge le,U.enlarge le,rest⟩
  let q := residueSize k
  have pos : 0<q := by dsimp [q,residueSize]; positivity
  let R := q^((f:ℝ)+u/2)
  have rp : 0<R := Real.rpow_pos_of_pos pos _
  have raw : ‖extensionSum A (Algebra.ofId k (Alg k)) ψ 0‖ ≤ (C:ℝ)*R := by
    by_cases hit : S.Nonempty
    · obtain ⟨m,N,D,hm,hd,grow⟩ := progression
      have sharp := polynomialPhase_firstTrace_of_progression base ι S P ψ odd nt
        (scalarDomain_infinite_of_nonempty E h pair hit) (E.originalScalarPhase_definedOver h l pair) size rp hd m hm N grow
      have ranks (i : ℕ) : ((base.withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ 0 i =
          (base.withGeometricRanks ι).rank A ψ 0 i :=
        (E.geometricRanks_originalScalar h l pair ⟨b,mask⟩ _ odd ι ψ i).trans
          (E.geometricRanks_originalScalar h l pair ⟨b,mask⟩ base odd ι ψ i).symm
      have capRank := (estimate k 0 (2+n) A ψ ((le_max_right ..).trans_lt good) size nt 0).1
      change ‖extensionSum A _ ψ 0‖ ≤ (∑ i ∈ Finset.range (2*(2+n)+1),
        ((base.withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ 0 i : ℕ)*R at sharp
      simp_rw [ranks] at sharp
      exact sharp.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast capRank) rp.le)
    · have off (x : Vec (Alg k) (2+n)) : x∉S := fun hx ↦ hit ⟨x,hx⟩
      have zero : extensionSum A (Algebra.ofId k (Alg k)) ψ 0=0 := by
        rw [show A=polynomialPhase S P from rfl,polynomialPhase_ground_sum]
        exact Finset.sum_eq_zero (fun _ _ ↦ ite_eq_right (off _))
      rw [zero,norm_zero]
      exact mul_nonneg (Nat.cast_nonneg _) rp.le
  let normDegree : ℤ := if pair then -2 else -1
  have normFactor : ‖(Fintype.card k : ℂ)^normDegree‖ = q^(normDegree:ℝ) := by
    rw [norm_zpow,Real.rpow_intCast]
    simp [q,residueSize]
  rw [E.originalScalarPhase_trace,norm_mul,normFactor]
  calc
    _ ≤ q^(normDegree:ℝ)*((C:ℝ)*R) := mul_le_mul_of_nonneg_left raw (Real.rpow_nonneg pos.le _)
    _ = (C:ℝ)*q^((f:ℝ)-(if pair then 2 else 1)+(u:ℝ)/2) := by
      dsimp only [R]
      rw [mul_left_comm,←Real.rpow_add pos]
      congr 2
      cases pair <;> simp [normDegree] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ C) (Real.rpow_nonneg pos.le _)

end DimensionGrowth
