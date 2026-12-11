/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricVertexZeroScalar
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseRatioJointRows
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioFixedScalarTraceRows
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioReferenceEstimate
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.BettiUniformBound

/-! The three fixed-scalar `Claim.cubicRatio` strata in the original fifth-scale budget,
when the tangential gradient determines U uniquely. -/
public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.QuadricVertexZero

theorem unique_rows {H : EtaleData} (ratio : Claim.cubicRatio H) (trace : Claim.traceAndWeights H)
    (betti : Claim.uniformBetti H) (N : ℕ) (room : 5≤N) :
    let n := N+4
    ∃ (p₀ b : ℕ) (A : ℝ), 0<A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
      p₀<ringChar k → ∀ (T : (Vec k N × (k × Vec k 3)) ≃ₗ[k] Vec k n)
      (Y : Dual k (Vec k n)) (Z : Vec k n →ₗ[k] Vec k 3), (∀ a y z,(Y.prod Z) (T (a,y,z))=(y,z)) →
      ∀ (F : Poly k n) (C : Poly k 3),F.IsHomogeneous 3 → C.IsHomogeneous 3 →
      Squarefree (geometric C) → effective C=3 → (∀ a z,eval (T (a,0,z)) F=eval z C) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (n+n) ↦ uniquePiece ψ F T Y (front z) (back z)) A b := by
  intro n
  obtain ⟨p,c,A,pos,fixed⟩ := CubicRatio.fixedScalarTraceRows H ratio trace betti
  obtain ⟨b,joint⟩ := ratioJointRows n 3 c (by decide) (by dsimp [n];omega)
  let source : List (ℝ×ℕ) := [(2,0),(5/2,1),(3,3)]
  let out := (0,0)::source.map (fun a ↦ (a.1+((n-3-3:ℕ):ℝ),(n-2-3)+a.2))
  refine ⟨p,max 4 b,A,pos,?_⟩
  intro k _ _ _ _ large T Y Z coord F C hom ch sq eff boundary ψ nt
  obtain ⟨t,units,classes⟩ := planeBase_threeCubeClasses (k:=k)
  let f := fun (i : Fin 3) ↦ extensionSum (ratioPhase C (t i)) (Algebra.ofId k (Alg k)) ψ
  have rowsFixed (i) : rows (f i) source c A := by
    simpa [f,source] using fixed k large 3 (by simp) C (t i) ψ (units i) nt ch sq eff
  let V (z : Vec k (n+n)) := uniquePiece ψ F T Y (front z) (back z)
  have table : rows V out b A := by
    apply joint k F Y Z t A source f V hom pos.le (by intro a ha;rcases (show a=(2,0) ∨ a=(5/2,1) ∨ a=(3,3) by simpa [source] using ha) with rfl|rfl|rfl <;> decide) rowsFixed
    intro z
    rcases unique_factor T Y Z coord F hom C ch boundary ψ nt t classes (front z) (back z) (by omega) with van|⟨l,κ,s,i,live,recov,amp⟩
    · exact Or.inl van
    · refine Or.inr ⟨front z,back z,l,κ,s,i,Fin.append_castAdd_natAdd.symm,live,recov,?_⟩
      exact (show n-3-3=N-2 by dsimp [n];omega).symm ▸ amp
  obtain ⟨S,bd,hit⟩ := table
  refine ⟨out,by simp [out,source],?_,S,fun a ha ↦ ⟨(bd a ha).1.enlarge (le_max_right ..),(bd a ha).2⟩,hit⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl|mem
  · norm_num [n];linarith [Nat.cast_nonneg (α:=ℝ) N]
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  have e₂ : n-3-3=N-2 := by dsimp [n];omega
  have e₁ : n-2-3=N-1 := by dsimp [n];omega
  rcases (show e=(2,0) ∨ e=(5/2,1) ∨ e=(3,3) by simpa [source] using he) with rfl|rfl|rfl <;>
    simp only [e₂,e₁,n,Nat.cast_add,Nat.cast_sub (by omega : 2≤N),Nat.cast_sub (by omega : 1≤N)] <;> push_cast <;> linarith

end DimensionGrowth.QuadricVertexZero
