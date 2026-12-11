/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryJointPhase
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreSupport
import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierReferenceInput
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportStrata

/-! Exceptional normal frequencies on the regular-centre chart of the count for a large ternary
quadratic block. For widths seven and eight one upper degree is enough to isolate the critical
row, with all scalar parameters varying on a common constructible set. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.RegularTernaryCentre
variable {k : Type} [Field k] [Fintype k] {m : ℕ}
local notation "K" => Alg k

theorem jointPhase_rank (A : Mat K m) (B : Fin m → Poly K 3) (c : Poly K 3)
    (v : Vec K m) (σ a d : K) (nz : σ≠0) (ψ : AddChar k ℂ) (l : Vec K 3) (i : ℕ) :
    referenceEtale.rank (jointPhase A B c) ψ (Fin.append (Fin.append v ![σ,a,d]) l) i =
      referenceEtale.rank (phase A B c v σ a d) ψ l i := by
  rw [referenceEtale_geometricFibreRanks k _ _ (jointPhase A B c) ψ _ i,
    referenceEtale_geometricFibreRanks k _ _ (phase A B c v σ a d) ψ l i]
  have frontApp {r s} (x : Vec K r) (y : Vec K s) : front (n:=s) (Fin.append x y)=x :=
    funext (Fin.append_left x y)
  have backApp {r s} (x : Vec K r) (y : Vec K s) : back (m:=r) (Fin.append x y)=y :=
    funext (Fin.append_right x y)
  have eq : (jointPhase A B c).geometricFibre (Fin.append (Fin.append v ![σ,a,d]) l) =
      (phase A B c v σ a d).geometricFibre l := by
    simp [Phase.geometricFibre,jointPhase,phase,frontApp,backApp,nz]
  rw [eq]

/-- Joint bounded complexity on the whole parameter space and identification
with the rank support on every nonzero scalar slice. -/
theorem jointPhase_support_fibres (m : ℕ) :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k], ringChar k≠2 →
      ∀ (A : Mat (Alg k) m) (B : Fin m → Poly (Alg k) 3) (c : Poly (Alg k) 3),
      (∀ i,(B i).totalDegree≤2) → c.totalDegree≤3 → ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ i : ℕ,
      ∃ E : Set (Vec (Alg k) ((m+3)+3)), complexity E b ∧
        ∀ (v : Vec (Alg k) m) (σ a d : Alg k), σ≠0 →
        ∀ l, Fin.append (Fin.append v ![σ,a,d]) l∈E ↔ referenceEtale.rank (phase A B c v σ a d) ψ l i≠0 := by
  obtain ⟨b,size⟩ := fourier_rankSupport_complexity referenceEtale Fourier.referenceEtale_fourier (m+10)
  refine ⟨b,?_⟩
  intro k _ _ odd A B c bh ch ψ nt i
  let E := {z | referenceEtale.rank (jointPhase A B c) ψ z i≠0}
  refine ⟨E,size k _ _ _ ψ odd (jointPhase_bounded A B c bh ch) nt i,?_⟩
  intro v σ a d nz l
  change referenceEtale.rank (jointPhase A B c) ψ _ i≠0 ↔ _
  rw [jointPhase_rank A B c v σ a d nz]

/-- A single bounded set in (v,σ,a,d,l) for each cohomological degree.
On each nonzero scalar slice it is the actual `Claim.regularTernaryCentre` support and has the
required codimension in the three normal frequencies. -/
theorem jointPhase_support (m : ℕ) :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k], ringChar k≠2 →
      ∀ (A : Mat (Alg k) m) (B : Fin m → Poly (Alg k) 3) (c : Poly (Alg k) 3),
      (∀ i,(B i).totalDegree≤2) → c.totalDegree≤3 → ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ i : ℕ,
      ∃ E : Set (Vec (Alg k) ((m+3)+3)), complexity E b ∧
        ∀ (v : Vec (Alg k) m) (σ a d : Alg k), σ≠0 →
        codimAtLeast {l | Fin.append (Fin.append v ![σ,a,d]) l∈E} (i-3) ∧
        ∀ l, Fin.append (Fin.append v ![σ,a,d]) l∈E ↔ referenceEtale.rank (phase A B c v σ a d) ψ l i≠0 := by
  obtain ⟨b,support⟩ := jointPhase_support_fibres m
  refine ⟨b,?_⟩
  intro k _ _ odd A B c bh ch ψ nt i
  obtain ⟨E,size,slices⟩ := support k odd A B c bh ch ψ nt i
  refine ⟨E,size,?_⟩
  intro v σ a d nz
  have read := slices v σ a d nz
  have eq : {l | Fin.append (Fin.append v ![σ,a,d]) l∈E} = {l | referenceEtale.rank (phase A B c v σ a d) ψ l i≠0} := Set.ext read
  exact ⟨eq ▸ referenceRank_codimension A B c v σ a d nz odd ψ nt i,read⟩

end DimensionGrowth.RegularTernaryCentre
