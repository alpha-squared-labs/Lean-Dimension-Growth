/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelFrame
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantQuotientRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.ResidueCubicQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantSectionEffective

/-! The effective matrix quotient over the actual residue field.
The geometric trace normal can be defined over an arbitrary extension.
The row table controls the original displacements outside the true
vertex, with all original frequency coordinates retained. -/

public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

theorem determinantSection_effectiveRank {k : Type} [Field k] [Infinite k] {n r : ℕ}
    {F : Poly k n} (model : determinantSection F r) :
    effective F = (if r=0 then 9 else 8) := by
  obtain ⟨N,U,rank,image,values⟩ := model
  let T := (traceLinearMap (Fin 3) k k).comp (LinearMap.mulLeft k N)
  have range : U.range=T.ker := SetLike.coe_injective image
  exact (determinantFrame_effective F N U image values).trans
    ((congrArg (fun V : Submodule k (Mat k 3) ↦ finrank k V) range).trans
      (determinantTraceKernel_finrank N r rank))

private theorem kernel_in_vertex {k : Type} [Field k] {n m : ℕ} (L : Vec k n →ₗ[k] Vec k m)
    (G : Poly k m) {w : Vec k n} (hw : L w=0) : w ∈ vertex (linearPullback L G) := by
  change polar (linearPullback L G) w=0
  rw [polar_linearPullback,hw,show polar G 0=0 by simp [polar],map_zero]

/-- Quotienting by any subspace of the original frame kernel
preserves the whole trace space and its given normal, including rank zero. -/
theorem determinantSection_surjectiveQuotient {k : Type} [Field k] [Infinite k] {n m r : ℕ}
    (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L) {F : Poly k n} {G : Poly k m}
    (eq : F=linearPullback L G) (model : determinantSection F r) : determinantSection G r := by
  obtain ⟨N,U,rank,image,values⟩ := model
  obtain ⟨J,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (y) : L (J y)=y := DFunLike.congr_fun right y
  have kernel := determinantFrame_vertexKernel F N U image values
  have same (x : Vec k n) : U (J (L x))=U x := by
    have killed : L (x-J (L x))=0 := by rw [map_sub,split,sub_self]
    have mem : x-J (L x) ∈ vertex F := eq ▸ kernel_in_vertex L G killed
    rw [kernel] at mem
    exact (sub_eq_zero.mp ((U.map_sub x _).symm.trans (show U (x-J (L x))=0 from mem))).symm
  refine ⟨N,U.comp J,rank,?_,?_⟩
  · rw [←image]
    exact Set.Subset.antisymm (by rintro _ ⟨y,rfl⟩; exact ⟨J y,rfl⟩)
      (by rintro _ ⟨x,rfl⟩; exact ⟨L x,same x⟩)
  · intro y
    have factor : eval (J y) F = eval y G := by rw [eq,eval_linearPullback,split]
    exact factor.symm.trans (values (J y))

/-- For both trace sections the geometric model over the algebraic
closure yields the fixed quarter-scale table on the original residue
coordinates. The Fourier frequencies of all true vertex directions
are accounted for by the lifted codimensions. -/
theorem determinantSection_nonvertexRows (cosets : Claim.determinantCosets) (n : ℕ) :
    ∃ C ≥ (0:ℝ), ∃ b p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (F : Poly k n) (ψ : AddChar k ℂ), geoForm 3 F → ψ ≠ 1 →
        (determinantSection (geometric F) 2 ∨ determinantSection (geometric F) 3) →
        ∃ Z : Vec k (n+n) → ℂ, rows Z (quotientFrequencyTable (n-8) determinantSectionTable) b C ∧
          ∀ h ∉ vertex F, ∀ l, ‖correlationFT ψ (centered F Set.univ) h l‖ ≤ ‖Z (Fin.append h l)‖ := by
  obtain ⟨C,pos,b,p,rows⟩ := determinantSection_originalRows cosets n
  refine ⟨C,pos,b,max 3 p,?_⟩
  intro k _ _ large F ψ geo nt model
  obtain ⟨r,kind,geom⟩ : ∃ r : ℕ, (r=2 ∨ r=3) ∧ determinantSection (geometric F) r := by
    rcases model with h|h
    · exact ⟨2,Or.inl rfl,h⟩
    · exact ⟨3,Or.inr rfl,h⟩
  have full : effective F=8 := (effective_baseChange (E:=Alg k) F).symm.trans
    ((determinantSection_effectiveRank geom).trans (ite_eq_right (by omega)))
  obtain ⟨G,L,J,split,eq,_,geoG⟩ := residueCubic_effectiveQuotient ((le_max_left ..).trans_lt large) geo full
  have onto : Function.Surjective L := fun y ↦ ⟨J y,split y⟩
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have orig : geometric F=linearPullback P (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have modelG := determinantSection_surjectiveQuotient P (geometricQuotient_surjective L onto) orig geom
  have typed : determinantSection (geometric G) 2 ∨ determinantSection (geometric G) 3 :=
    kind.elim (fun two ↦ Or.inl (two ▸ modelG)) (fun three ↦ Or.inr (three ▸ modelG))
  let Z (z : Vec k (n+n)) := if L (front z)=0 then 0 else correlationFT ψ (centered F Set.univ) (front z) (back z)
  refine ⟨Z,?_,?_⟩
  · simpa only [Z,eq] using rows k ((le_max_right ..).trans_lt large) L onto G ψ geoG.1 nt typed
  intro h outside l
  have nz : L h≠0 := fun hit ↦ outside (eq ▸ kernel_in_vertex L G hit)
  simp only [Z,show front (Fin.append h l)=h from funext (Fin.append_left h l),
    show back (Fin.append h l)=l from funext (Fin.append_right h l),nz,ite_false,le_refl]

end DimensionGrowth
