/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreOppositeRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryOppositeRows
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantResidueQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeNormalResidueQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourier

/-! The eight-variable endpoint estimates over the actual residue field, including every original
vertex direction. The Fourier frequencies along the vertex must vanish
and each such condition accompanies exactly one factor of the field size. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Lifting a scalar row table with any mask on the quotient. Both
endpoints and both scalar parameters are tested in the same quotient. -/
theorem scalarPiece_nonzeroQuotientRows (m n b : ℕ) :
    ∃ d : ℕ, ∀ (k : Type) [Field k] [Fintype k] (L : Vec k n →ₗ[k] Vec k m), Function.Surjective L →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ (G : Poly k m) (S : Set (Vec k m))
        (keep : Vec k m → Vec k m → k → k → Prop) (C : ℝ) (T : List (ℝ × ℕ)), 0≤C →
      rows (fun z ↦ if front z=0 then 0 else scalarPiece ψ G S keep (front z) (back z)) T b C →
      rows (fun z ↦ if L (front z)=0 then 0 else scalarPiece ψ (linearPullback L G) (L ⁻¹' S)
        (fun h x ↦ keep (L h) (L x)) (front z) (back z)) (quotientFrequencyTable (n-m) T) d C := by
  obtain ⟨d,_,lift⟩ := quotientFrequency_rows m n b
  refine ⟨d,?_⟩
  intro k _ _ L onto ψ nt G S keep C T cp table
  obtain ⟨R,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (x) : L (R x)=x := DFunLike.congr_fun right x
  have rk := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
  have kernel : finrank k L.ker=n-m := by omega
  have hd {s t : ℕ} (x : Vec k s) (y : Vec k t) : front (Fin.append x y)=x := funext (Fin.append_left x y)
  have tl {s t : ℕ} (x : Vec k s) (y : Vec k t) : back (Fin.append x y)=y := funext (Fin.append_right x y)
  apply lift k L (quotientFourierFrequency L) onto C _ _ T cp table
  · intro h v
    simp only [hd,tl]
    by_cases zero : L h=0
    · simp [zero]
    simp only [zero,ite_false]
    have eq := scalarPiece_surjectivePullback ψ nt L R split G S keep h (quotientFourierFrequency L v)
    simp only [quotientFourierFrequency_section L R split v,kernel] at eq
    exact eq.1 trivial
  · intro h l off
    simp only [hd,tl]
    by_cases zero : L h=0
    · simp [zero]
    simp only [zero,ite_false]
    exact (scalarPiece_surjectivePullback ψ nt L R split G S keep h l).2 (fun eq ↦ off ⟨_,eq⟩)

/-- Passing to the original residue-field effective quotient preserves
the geometric rank-one normal of a determinant section. -/
theorem determinantRankOne_residueQuotient {k : Type} [Field k] [Fintype k] {n : ℕ} {F : Poly k n}
    (char : 3<ringChar k) (geo : geoForm 3 F) (det : determinantSection (geometric F) 1) :
    effective F=8 ∧ ∃ (G : Poly k 8) (L : Vec k n →ₗ[k] Vec k 8),Function.Surjective L ∧
      F=linearPullback L G ∧ geoForm 3 G ∧ determinantSection (geometric G) 1 := by
  let φ := algebraMap k (Alg k)
  have eff : effective F = 8 := (effective_baseChange (E:=Alg k) F).symm.trans (determinantSection_effectiveRank det)
  obtain ⟨G,L,J,split,eq,_,geoG⟩ := residueCubic_effectiveQuotient char geo eff
  have onto : Function.Surjective L := fun x ↦ ⟨J x,split x⟩
  let T := (L.toMatrix'.map φ).mulVecLin
  have lifted : geometric F=linearPullback T (geometric G) := eq ▸ linearPullback_baseChange φ L G
  exact ⟨eff,G,L,onto,eq,geoG,determinantSection_surjectiveQuotient T (geometricQuotient_surjective L onto) lifted det⟩

/-- The actual eight-variable residue quotient preserves either model
including the five-output case with a projective base point. -/
theorem eightModel_residueQuotient {k : Type} [Field k] [Fintype k] {n : ℕ} {F : Poly k n}
    (char : 3<ringChar k) (geo : geoForm 3 F)
    (model : determinantSection (geometric F) 1 ∨ geomNormal F 3 5 (fun _ ↦ True)) :
    effective F=8 ∧ ∃ (G : Poly k 8) (L : Vec k n →ₗ[k] Vec k 8), Function.Surjective L ∧
      F=linearPullback L G ∧ geoForm 3 G ∧ (determinantSection (geometric G) 1 ∨ geomNormal G 3 5 (fun _ ↦ True)) := by
  let φ := algebraMap k (Alg k)
  rcases model with det|five
  · obtain ⟨eff,G,L,onto,eq,geoG,present⟩ := determinantRankOne_residueQuotient char geo det
    exact ⟨eff,G,L,onto,eq,geoG,Or.inl present⟩
  · have odd : (2:k)≠0 := Ring.two_ne_zero (by omega)
    let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr odd⟩
    obtain ⟨eff,G,L,onto,eq,geoG,present⟩ := normalForms_residueQuotient _ (fun M W _ form hom ↦
      (fiveTernary_oppositeGeometry M W hom form).1) char geo five
    exact ⟨eff,G,L,onto,eq,geoG,Or.inr present⟩

theorem surjectiveQuotient_vertex_of_effective {k : Type} [Field k] {n m : ℕ} {F : Poly k n}
    (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L) (G : Poly k m) (eq : F=linearPullback L G)
    (rank : effective F=m) : vertex F=(L.ker : Set (Vec k n)) := by
  obtain ⟨vertexEq,dim⟩ := vertex_kernel_rank F
  rw [vertexEq]
  apply congrArg SetLike.coe
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro x hx
    change polar F x=0
    rw [eq,polar_linearPullback,show L x=0 from hx,show polar G 0=0 by simp [polar],map_zero]
  · have total := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at total
    rw [rank] at dim
    exact Nat.add_left_cancel (total.trans dim.symm)

/-- The full opposite-scalar term of both eight-effective models in
`Claim.ternaryQuadricsOrRankOneSection`, on the actual n primal and n dual variables off the
original vertex. -/
theorem eightModel_originalOppositeRows (n : ℕ) :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n) (ψ : AddChar k ℂ),
      3<ringChar k → geoForm 3 F → ψ≠1 →
      (determinantSection (geometric F) 1 ∨ geomNormal F 3 5 (fun _ ↦ True)) →
      rows (fun z : Vec k (n+n) ↦ if front z∈vertex F then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
        (quotientFrequencyTable (n-8) (oppositeRankTable 8 eightVariableOppositeCost)) b 2 := by
  obtain ⟨b,det⟩ := rankOneSection_oppositeRows
  obtain ⟨c,five⟩ := fiveTernary_oppositeRows
  obtain ⟨d,lift⟩ := scalarPiece_nonzeroQuotientRows 8 n (max b c)
  refine ⟨d,?_⟩
  intro k _ _ F ψ char geo nt model
  obtain ⟨eff,G,L,onto,eq,geoG,kind⟩ := eightModel_residueQuotient char geo model
  have nz (j : ℕ) (lo : 0 < j) (hi : j ≤ 3) : (j:k) ≠ 0 := fun zero ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k j).mp zero))
  let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  have table : rows (fun z : Vec k (8+8) ↦ if front z=0 then 0 else
      scalarPiece ψ G Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
      (oppositeRankTable 8 eightVariableOppositeCost) (max b c) 2 := by
    rcases kind with h|h
    · obtain ⟨S,sets,amp⟩ := det k G ψ geoG.1 h nt (by omega)
      exact ⟨S,fun a ha ↦ ⟨(sets a ha).1.enlarge (le_max_left ..),(sets a ha).2⟩,amp⟩
    · obtain ⟨S,sets,amp⟩ := five k G ψ geoG.1 h nt (by omega)
      exact ⟨S,fun a ha ↦ ⟨(sets a ha).1.enlarge (le_max_right ..),(sets a ha).2⟩,amp⟩
  have kernel := surjectiveQuotient_vertex_of_effective L onto G eq eff
  rw [kernel,eq]
  simpa only [Set.preimage_univ,SetLike.mem_coe,LinearMap.mem_ker] using
    lift k L onto ψ nt G Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) 2 _ (by norm_num) table

end DimensionGrowth
