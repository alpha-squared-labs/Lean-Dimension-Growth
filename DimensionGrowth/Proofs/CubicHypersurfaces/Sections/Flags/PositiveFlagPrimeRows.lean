/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagPrimeBoxes
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagLowHessian

/-! Both scalar rows at the selected prime, on the same original
displacements, and the low-rank locus for the deleted opposite term. -/

public noncomputable section
open Module NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem positiveFlag_primeRows (opposite : Claim.fullOppositeRows) (n s : ℕ) (large : 9 ≤ s) :
    ∃ d c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n))
      (B A W C Cₗ : ℝ) (b : ℕ) (I J : Ideal (𝓞 K)), PositiveFlagBox F H s B A →
      PositiveFlagPrimeBox F H B A W C Cₗ b 3 I J →
      ∀ (k : Type) [Field k] [Fintype k] (φ : 𝓞 K →+* k), RingHom.ker φ=J → ∀ ψ : AddChar k ℂ, ψ≠1 →
        let G := map φ F
        let r := (algebraMap k (Alg k)).comp φ
        let E := sectionVertexSpace (map (algebraMap (𝓞 K) K) F) H
        let V := integralPlaneReduction E r
        let T := {h : Vec (Alg k) n | h∉V ∧ (hessian (geometric G) h).rank ≤ 2}
        (∀ h : Vec (𝓞 K) n, inReduction E J h ↔ geomGrid (V:Set _) (φ ∘ h)) ∧
        complexity T c ∧ codimAtLeast T 5 ∧
        ∃ O : Set (Vec (Alg k) n), admissibleOpen (integralPlaneReduction H r) O b ∧
          fitsFifth (fun z : Vec k (n+n) ↦ if geomGrid (V:Set _) (front z) then 0 else
            scalarPiece ψ G {x | geomGrid O x} (fun _ _ a t ↦ a*t*(a+t) ≠ 0) (front z) (back z)) Cₗ b ∧
          fitsFifth (fun z : Vec k (n+n) ↦ if geomGrid (V:Set _) (front z) then 0 else
            scalarPiece ψ G Set.univ (fun _ _ a t ↦ t≠0 ∧ a = -t) (front z) (back z)) 2 d := by
  obtain ⟨d,full⟩ := positiveFlag_oppositeRows_original opposite n s large
  obtain ⟨c,locus⟩ := positiveFlag_lowHessian_original n s large
  refine ⟨d,c,?_⟩
  intro K _ _ F H B A W C Cₗ b I J data primes k _ _ φ res ψ nontriv G r E V T
  obtain ⟨char,geo,pos,ground,_⟩ := primes.reduction k φ res
  obtain ⟨rank,cod,_⟩ := primes.geometry k φ res
  obtain ⟨_,eqVertex,_,member⟩ := primes.vertex k φ res
  let H₀ := integralPlaneReduction H φ
  have flag : positiveBinaryFlag (geometric G) (baseSpace H₀) := ground.symm ▸ pos
  have vEq : V = sectionVertexSpace (geometric G) (baseSpace H₀) := ground.symm ▸ eqVertex
  have eff := rank.trans data.rank
  have dims := locus k G char geo eff cod H₀ flag
  have row := full k G ψ char nontriv geo eff cod H₀ flag
  obtain ⟨O,openSet,nonopp⟩ := primes.rows k φ res ψ nontriv
  refine ⟨fun h ↦ ?_,?_,?_,O,openSet,nonopp,?_⟩
  · change inReduction E J h ↔ r ∘ h ∈ V
    rw [show V=sectionVertexSpace (geometric G) (integralPlaneReduction H r) from eqVertex]
    exact member h
  · dsimp only [T]
    rw [vEq]
    exact dims.1
  · dsimp only [T]
    rw [vEq]
    exact dims.2
  · rw [vEq]
    exact row

end DimensionGrowth
