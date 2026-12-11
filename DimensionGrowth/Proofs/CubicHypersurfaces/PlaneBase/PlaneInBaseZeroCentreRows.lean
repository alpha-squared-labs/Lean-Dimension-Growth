/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseZeroCentreFactor
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseRatioJointRows
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioFixedScalarTraceRows
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioReferenceEstimate
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.BettiUniformBound

/-! The eight-variable zero-centre rows of the count with a plane in the base, on the original
endpoint mask and in the original sixteen shift and frequency coordinates. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

def planeBase_zeroCentreTable : List (ℝ × ℕ) := [(0,0),(4,3),(9/2,4),(5,6)]

theorem planeBase_zeroCentreThird : ∀ a∈planeBase_zeroCentreTable,4*a.1-a.2≤14 := by
  intro a h
  obtain rfl|rfl|rfl|rfl : a=(0,0) ∨ a=(4,3) ∨ a=(9/2,4) ∨ a=(5,6) := by simpa [planeBase_zeroCentreTable] using h
  all_goals norm_num

private theorem planeBase_zeroCentreTable_subset (m : ℕ) (branch : m=2 ∨ m=3) :
    let src : List (ℝ × ℕ) := if m=2 then [(3/2,0),(2,2)] else [(2,0),(5/2,1),(3,3)]
    (0,0)::src.map (fun a ↦ (a.1+((5-m:ℕ):ℝ),(6-m)+a.2)) ⊆ planeBase_zeroCentreTable := by
  intro src a ha
  rcases branch with rfl|rfl
  · norm_num [src] at ha
    rcases ha with rfl|rfl|rfl <;> norm_num [planeBase_zeroCentreTable]
  · norm_num [src] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> norm_num [planeBase_zeroCentreTable]

set_option maxHeartbeats 600000 in
/-- Uniform constants precede the finite field, cubic and additive character.
The marked hyperplane realizing these rows is the original Hessian-rank mask. -/
theorem planeBase_zeroCentreRows_of_ratio {H : EtaleData}
    (ratio : Claim.cubicRatio H) (trace : Claim.traceAndWeights H) (betti : Claim.uniformBetti H) :
    ∃ (p₀ b : ℕ) (A : ℝ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ F : Poly k 8,F.IsHomogeneous 3 → singularCodim F 3 →
        (geomNormal F 4 4 fun M ↦ containsPlane M.base) →
      ∃ Y : Dual k (Vec k 8),
        (∀ x,x∈baseSpace Y.ker ↔ (hessian (geometric F) x).rank≤5) ∧
        ∀ (ψ : AddChar k ℂ),ψ≠1 →
        rows (fun z : Vec k (8+8) ↦ scalarPiece ψ F {x | Y x≠0}
          (fun h x b r ↦ b*r*(b+r)≠0 ∧ Y (x+(r/(b+r)) • h)=0) (front z) (back z))
          planeBase_zeroCentreTable b A := by
  classical
  obtain ⟨p,b,A,pos,fixed⟩ := CubicRatio.fixedScalarTraceRows H ratio trace betti
  let bound (m : ℕ) := if h : m≤3 then (planeBase_ratioJointRows m b h).choose else 0
  let B := max 16 (max (bound 2) (bound 3))
  refine ⟨max 3 p,B,A,pos,?_⟩
  intro k _ _ large F hom cod shape
  have tame : 3<ringChar k := (le_max_left ..).trans_lt large
  let : NeZero (2:k) := ⟨fun zero ↦ (show 2<ringChar k by omega).not_ge
    (Nat.le_of_dvd (by decide) ((ringChar.spec k 2).mp (by simpa using zero)))⟩
  let : NeZero (3:k) := ⟨fun zero ↦ tame.not_ge
    (Nat.le_of_dvd (by decide) ((ringChar.spec k 3).mp (by simpa using zero)))⟩
  obtain ⟨m,C,G,T,Y,branch,hC,red,eff,_,_,block,marked,_⟩ := planeBase_residueBlock F tame hom cod shape
  refine ⟨Y,marked,?_⟩
  intro ψ nt
  let v := fun z : Vec k (8+8) ↦ scalarPiece ψ F {x | Y x≠0}
    (fun h x b r ↦ b*r*(b+r)≠0 ∧ Y (x+(r/(b+r)) • h)=0) (front z) (back z)
  let src : List (ℝ × ℕ) := if m=2 then [(3/2,0),(2,2)] else [(2,0),(5/2,1),(3,3)]
  let table : List (ℝ × ℕ) := (0,0)::src.map (fun a ↦ (a.1+((5-m:ℕ):ℝ),(6-m)+a.2))
  have cap (a) (h : a∈src) : a.2 ≤ m+1 := by
    rcases branch with rfl|rfl
    · simp [src] at h
      rcases h with rfl|rfl <;> decide
    · simp [src] at h
      rcases h with rfl|rfl|rfl <;> decide
  obtain ⟨t,unit,classes⟩ := planeBase_threeCubeClasses (k:=k)
  obtain ⟨Z,values⟩ := planeBase_zeroCentreFactor branch F hom C hC G T Y block ψ nt t classes
  let traces (i : Fin 3) := extensionSum (ratioPhase C (t i)) (Algebra.ofId k (Alg k)) ψ
  have allRows (i) : rows (traces i) src b A :=
    fixed k ((le_max_right ..).trans_lt large) m branch C (t i) ψ (unit i) nt hC red eff
  have small : m≤3 := by omega
  have use := (planeBase_ratioJointRows m b small).choose_spec k F Y Z t A src traces v hom pos.le cap allRows
  have result : rows v table (bound m) A := by
    rw [show bound m=(planeBase_ratioJointRows m b small).choose from dite_eq_left small]
    apply use
    intro z
    rcases values z with zero|⟨l,κ,s,i,on,coord,amplitude⟩
    · exact Or.inl zero
    · exact Or.inr ⟨front (m:=8) (n:=8) z,back (m:=8) (n:=8) z,l,κ,s,i,(Fin.append_castAdd_natAdd (m:=8) (n:=8) (f:=z)).symm,on,coord,amplitude⟩
  have size : bound m ≤ B := by rcases branch with rfl|rfl <;> dsimp only [B] <;> omega
  have subset : table⊆planeBase_zeroCentreTable := planeBase_zeroCentreTable_subset m branch
  obtain ⟨S,props,cover⟩ := result
  let R (a : ℝ × ℕ) := if a∈table then S a else ∅
  refine ⟨R,?_,?_⟩
  · intro a _
    by_cases old : a∈table
    · simpa only [R,ite_eq_left old] using And.intro ((props a old).1.enlarge size) (props a old).2
    · simp only [R,ite_eq_right old]
      exact ⟨⟨le_max_left ..,[],by simp,by simp,by simp⟩,Or.inl rfl⟩
  · intro z
    obtain ⟨a,ha,hit,est⟩ := cover z
    exact ⟨a,subset ha,by simpa only [R,ite_eq_left ha] using hit,est⟩

/-- The eight-variable rows for the reference étale realization. -/
theorem planeBase_zeroCentreRows :
    ∃ (p₀ b : ℕ) (A : ℝ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ F : Poly k 8,F.IsHomogeneous 3 → singularCodim F 3 →
        (geomNormal F 4 4 fun M ↦ containsPlane M.base) →
      ∃ Y : Dual k (Vec k 8),
        (∀ x,x∈baseSpace Y.ker ↔ (hessian (geometric F) x).rank≤5) ∧
        ∀ (ψ : AddChar k ℂ),ψ≠1 →
        rows (fun z : Vec k (8+8) ↦ scalarPiece ψ F {x | Y x≠0}
          (fun h x b r ↦ b*r*(b+r)≠0 ∧ Y (x+(r/(b+r)) • h)=0) (front z) (back z))
          planeBase_zeroCentreTable b A :=
  planeBase_zeroCentreRows_of_ratio CubicRatio.cubicRatio_proved
    Deligne.referenceEtale_traceAndWeights referenceEtale_uniformBetti

end DimensionGrowth
