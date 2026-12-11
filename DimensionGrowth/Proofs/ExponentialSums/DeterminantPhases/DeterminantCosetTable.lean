/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetLevelFourRow
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetLevelSixRow
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Selection of the largest applicable determinant row in the
original geometric coordinates. Two rows of amplitude four have
different geometric codimensions and retain their own supports. -/

public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

theorem determinantCoset_tableOfBounds {k : Type} [Field k] [Fintype k]
    (V : Vec k (8+8) → ℂ) (C : ℝ) {b₁ b₂ b₆ b₁₂ : ℕ}
    (P Q S T : Set (Vec (Alg k) (8+8)))
    (cp : complexity P b₁) (dp : codimAtLeast P 1)
    (cq : complexity Q b₂) (dq : codimAtLeast Q 2)
    (cs : complexity S b₆) (ds : codimAtLeast S 6)
    (ct : complexity T b₁₂) (dt : codimAtLeast T 12)
    (bound : ∀ (z : Vec k (8+8)) (e : ℕ), 3≤e →
      (extendVec (algebraMap k (Alg k)) z∈P → 4≤e) → (extendVec (algebraMap k (Alg k)) z∈Q → 4≤e) →
      (extendVec (algebraMap k (Alg k)) z∈S → 5≤e) → (extendVec (algebraMap k (Alg k)) z∈T → 6≤e) →
      ‖V z‖≤C*residueSize k^e) :
    rows V [(3,0),(4,1),(4,2),(5,6),(6,12)] (17+b₁+b₂+b₆+b₁₂) C := by
  let W (a : ℝ × ℕ) : Set (Vec (Alg k) (8+8)) := match a.2 with
    | 0 => Set.univ
    | 1 => P
    | 2 => Q
    | 6 => S
    | _ => T
  let chart : Chart (Alg k) (8+8) := ⟨[],[]⟩
  have whole : complexity (Set.univ : Set (Vec (Alg k) (8+8))) 17 :=
    ⟨by decide,[chart],by simp,by simp [chart,Chart.bounded],by simp [chart,Chart.carrier]⟩
  refine ⟨W,?_,?_⟩
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl
    · exact ⟨whole.enlarge (by omega),Or.inr ⟨by decide,by simpa only [W,Nat.sub_zero] using (affineDim_univ (8+8)).le⟩⟩
    · exact ⟨cp.enlarge (by omega),dp⟩
    · exact ⟨cq.enlarge (by omega),dq⟩
    · exact ⟨cs.enlarge (by omega),ds⟩
    · exact ⟨ct.enlarge (by omega),dt⟩
  intro z
  let w := extendVec (algebraMap k (Alg k)) z
  let tab : List (ℝ × ℕ) := [(3,0),(4,1),(4,2),(5,6),(6,12)]
  have choose (e j : ℕ) (entry : ((e:ℝ),j)∈tab) (on : w∈W (e,j))
      (ord : 3≤e) (p : w∈P → 4≤e) (q : w∈Q → 4≤e) (s : w∈S → 5≤e) (t : w∈T → 6≤e) :
      ∃ a∈tab, w∈W a ∧ ‖V z‖ ≤ C*residueSize k^a.1 :=
    ⟨_,entry,on,by simpa only [Real.rpow_natCast] using bound z e ord p q s t⟩
  by_cases t : w∈T
  · exact choose 6 12 (by norm_num [tab]) t (by decide) (fun _ ↦ by decide) (fun _ ↦ by decide)
      (fun _ ↦ by decide) (fun _ ↦ le_rfl)
  by_cases s : w∈S
  · exact choose 5 6 (by norm_num [tab]) s (by decide) (fun _ ↦ by decide) (fun _ ↦ by decide)
      (fun _ ↦ le_rfl) (fun h ↦ (t h).elim)
  by_cases q : w∈Q
  · exact choose 4 2 (by norm_num [tab]) q (by decide) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (fun h ↦ (s h).elim) (fun h ↦ (t h).elim)
  by_cases p : w∈P
  · exact choose 4 1 (by norm_num [tab]) p (by decide) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (fun h ↦ (s h).elim) (fun h ↦ (t h).elim)
  exact choose 3 0 (by norm_num [tab]) (Set.mem_univ _) le_rfl
    (fun h ↦ (p h).elim) (fun h ↦ (q h).elim) (fun h ↦ (s h).elim) (fun h ↦ (t h).elim)

end DimensionGrowth
