/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSliceFrequencies
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarFrequencyStrata
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Geometry required of the dual (2,3) section, and its conversion into
both tables in `Claim.polarSlice` at the original additive character. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Projective contact assertions expressed on affine cones, uniformly
in the two leading forms. The zero frequency belongs to both jump sets. -/
def PolarSliceFrequencyGeometry : Prop :=
  ∀ m ∈ [5,6], ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
    ∀ Q F : Poly (Alg k) m, Q.IsHomogeneous 2 → F.IsHomogeneous 3 → singularCone F⊆{0} →
      affineDim {x | eval x Q=0 ∧ eval x F=0} = ↑(m-2) → dimAtMost (singularCI ![Q,F]) 1 →
      codimAtLeast (polarFrequencyJump Q F 0) 1 ∧ codimAtLeast (polarFrequencyJump Q F 1) 3 ∧
      ∀ v : Vec (Alg k) m, v≠0 →
        affineDim (homogeneousSection Q F (linForm v)) = ↑(m-3) ∧
        dimAtMost (polarFrequencySingular Q F v) 2 ∧
        (singularCI ![Q,F]⊆{0} → dimAtMost (polarFrequencySingular Q F v) 1)

theorem polarSlice_of_frequencyGeometry {H : EtaleData} (katz : Claim.singularAtInfinity H)
    (marmon : Claim.affineCompleteIntersection) (geometry : PolarSliceFrequencyGeometry) : Claim.polarSlice := by
  intro m hm
  have sizes : m=5 ∨ m=6 := by simpa using hm
  obtain ⟨A,zeroBound⟩ := polarSlice_zeroFrequency marmon m (by omega)
  obtain ⟨C,p,nonzeroBound⟩ := polarSlice_nonzeroFrequency katz m sizes
  obtain ⟨g,shapes⟩ := geometry m hm
  obtain ⟨b,complex⟩ := polarFrequencyJump_complexity m
  let budget := max (m+1) b
  let constant := max A C
  refine ⟨constant,budget,max p g,?_⟩
  intro k _ _ large prime q f ψ nontriv dq df top Q F dim isolated S
  have quad : Q.IsHomogeneous 2 := by
    change (geometric (homogeneousComponent q.totalDegree q)).IsHomogeneous 2
    rw [dq]; exact (homogeneousComponent_mem 2 q).map _
  have cubic : F.IsHomogeneous 3 := by
    change (geometric (homogeneousComponent f.totalDegree f)).IsHomogeneous 3
    rw [df]; exact (homogeneousComponent_mem 3 f).map _
  obtain ⟨first,second,sections⟩ := shapes k ((le_max_right ..).trans_lt large) Q F quad cubic top dim isolated
  let J := polarFrequencyJump Q F
  let supports (a : ℝ × ℕ) : Set (Vec (Alg k) m) := if a.2=0 then Set.univ else if a.2=1 then J 0 else J 1
  have whole : complexity (Set.univ : Set (Vec (Alg k) m)) budget := by
    let chart : Chart (Alg k) m := ⟨[],[]⟩
    have bounded : chart.bounded 0 := by simp [chart,Chart.bounded]
    have h := (Chart.complexity_carrier bounded).enlarge (show m+0+1≤budget by simp [budget])
    simpa [chart,Chart.carrier] using h
  have comp (t) : complexity (J t) budget :=
    (complex _ Q F (quad.totalDegree_le.trans (by decide)) cubic.totalDegree_le t).enlarge (le_max_right ..)
  let a₀ : ℝ × ℕ := (((m:ℝ)-2)/2,0)
  let a₁ : ℝ × ℕ := (((m:ℝ)-1)/2,1)
  let a₂ : ℝ × ℕ := ((m:ℝ)/2,3)
  have shape (a) (mem : a=a₀ ∨ a=a₁ ∨ a=a₂) : complexity (supports a) budget ∧ codimAtLeast (supports a) a.2 := by
    rcases mem with rfl|rfl|rfl
    · exact ⟨whole,Or.inr ⟨Nat.zero_le _,by simp [supports,a₀,affineDim_univ]⟩⟩
    · exact ⟨comp 0,first⟩
    · exact ⟨comp 1,second⟩
  have over (v : Vec k m) : (extendVec (algebraMap k (Alg k)) v=0) ↔ v=0 := by
    constructor
    · intro eq; funext i
      exact (algebraMap k (Alg k)).injective ((congrFun eq i).trans (map_zero _).symm)
    · rintro rfl; exact funext fun _ ↦ map_zero _
  have pos : 0≤residueSize k := Nat.cast_nonneg _
  have zero (s : ℤ) (low : -1≤s) (good : dimAtMost (singularCI ![Q,F]) (s+1)) :
      ‖S 0‖ ≤ constant * residueSize k^(((m:ℝ)+s)/2) := by
    have h := zeroBound k prime q f ψ s dq df dim low good
    exact (by simpa [S] using h : ‖S 0‖≤A*residueSize k^(((m:ℝ)+s)/2)).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg pos _))
  have nonzero (v : Vec k m) (nv : v≠0) (j : ℕ) (good : dimAtMost
      (polarFrequencySingular Q F (extendVec (algebraMap k (Alg k)) v)) j) :
      ‖S v‖ ≤ constant * residueSize k^(((m:ℝ)-2+j)/2) := by
    have cut := (sections _ (mt (over v).mp nv)).1
    have lin : geometric (linForm v)=linForm (extendVec (algebraMap k (Alg k)) v) :=
      polarFrequency_extend _ v
    have h := nonzeroBound k ((le_max_left ..).trans_lt large) q f ψ v j dq df nontriv nv dim
      (lin ▸ cut) (lin ▸ good)
    exact (by simpa [S,nv] using h : ‖S v‖≤C*residueSize k^(((m:ℝ)-2+j)/2)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg pos _))
  have both (smooth : Bool) (retain : smooth=true → singularCI ![Q,F]⊆{0}) :
      rows S (polarSliceRows m smooth) budget constant := by
    refine ⟨supports,fun a ha ↦ shape a ?_,?_⟩
    · cases smooth
      · simpa [polarSliceRows,a₀,a₁,a₂] using ha
      · have mem : a=a₀ ∨ a=a₁ := by simpa [polarSliceRows,a₀,a₁] using ha
        exact mem.imp_right Or.inl
    intro v
    let w := extendVec (algebraMap k (Alg k)) v
    have row₀ : a₀∈polarSliceRows m smooth := by cases smooth <;> simp [polarSliceRows,a₀]
    have row₁ : a₁∈polarSliceRows m smooth := by cases smooth <;> simp [polarSliceRows,a₁]
    by_cases nv : v=0
    · subst v
      have origin := (over 0).mpr rfl
      cases smooth
      · exact ⟨a₂,by simp [polarSliceRows,a₂],Or.inl origin,by simpa [a₂] using zero 0 (by decide) (by simpa using isolated)⟩
      · have z := zero (-1) (by decide) (by simpa using dimAtMost_zero_of_finite ((Set.finite_singleton _).subset (retain rfl)))
        refine ⟨a₁,row₁,Or.inl origin,?_⟩
        simpa [a₁,sub_eq_add_neg] using z
    have nw : w≠0 := mt (over v).mp nv
    by_cases small : dimAtMost (polarFrequencySingular Q F w) 0
    · exact ⟨a₀,row₀,Set.mem_univ _,by simpa [a₀] using nonzero v nv 0 small⟩
    have freq₁ (bound : dimAtMost (polarFrequencySingular Q F w) 1) : ‖S v‖≤constant*residueSize k^a₁.1 := by
      simpa only [Nat.cast_one,show ((m:ℝ)-2+1)/2=((m:ℝ)-1)/2 by ring,a₁] using nonzero v nv 1 bound
    by_cases medium : dimAtMost (polarFrequencySingular Q F w) 1
    · exact ⟨a₁,row₁,Or.inr small,freq₁ medium⟩
    have info := (sections w nw).2
    cases smooth
    · exact ⟨a₂,by simp [polarSliceRows,a₂],Or.inr medium,by simpa [a₂] using nonzero v nv 2 info.1⟩
    · exact (medium (info.2 (retain rfl))).elim
  exact ⟨both false (by simp),fun h ↦ both true (fun _ ↦ h)⟩

end DimensionGrowth
