/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourDisplacementRanks
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightVariableOppositeRows
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeEndpoints
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointRows
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback

/-! Opposite scalars on the actual finite field. Their unmasked Fourier
rows and the exceptional shifts for both removed endpoint hyperplanes
require only a geometric four-output presentation. -/
public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.ExceptionalFour

theorem geometricRanks {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    (F : Poly k 8) (hom : F.IsHomogeneous 3) (sing : affineDim (singularCone F)=4) (model : exceptionalFour F) :
    codimAtLeast {h | (hessian F h).rank≤2} 4 ∧ codimAtLeast {h | (hessian F h).rank≤4} 1 := by
  obtain ⟨G,hg,L,sur,form⟩ := (presentation_iff F).mp model
  have dim : finrank k (Vec k 8)=finrank k (Vec k 4 × Vec k 4) := by simp [finrank_prod]
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr sur,sur⟩
  apply displacementRanks F hom sing G hg e
  intro h
  rw [←normal_value G hg];exact form h

/-- The unmasked opposite-scalar table at theta=1/4, for the original
finite-field polynomial and character in its eight effective variables. -/
theorem unmaskedOppositeRows : ∃ b : ℕ,∀ (k : Type) [Field k] [Fintype k]
    (F : Poly k 8) (ψ : AddChar k ℂ),3<ringChar k → F.IsHomogeneous 3 → singularCodim F 3 →
    exceptionalFour (geometric F) → ψ≠1 →
    rows (fun z : Vec k (8+8) ↦ if front z=0 then 0 else
      scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
      (oppositeRankTable 8 eightVariableOppositeCost) b 2 := by
  obtain ⟨b,applyRows⟩ := eightVariable_oppositeRows
  refine ⟨b,?_⟩
  intro k _ _ F ψ char hom cod model nt
  have nz (i : ℕ) (lo : 0 < i) (hi : i≤3) : (i:k)≠0 := fun zero ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k i).mp zero))
  let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (3:k))⟩
  obtain ⟨d,hd,eq⟩ := cod
  obtain rfl : d=4 := by omega
  obtain ⟨low,mid⟩ := geometricRanks (geometric F) (hom.map _) (by simpa using hd) model
  exact applyRows k F ψ hom ((effective_baseChange (E:=Alg k) F).symm.trans (effective_eq (hom.map _) model))
    nt (by omega) low mid

/-- The unmasked transform off the vertex in all the original coordinates,
including the dual support and the multiplicity of the vertex fibers. -/
theorem originalUnmaskedOppositeRows (n : ℕ) : ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k]
    (F : Poly k n) (ψ : AddChar k ℂ), 3<ringChar k → geoForm 3 F → singularCodim F 3 →
    exceptionalFour (geometric F) → ψ≠1 →
    rows (fun z : Vec k (n+n) ↦ if front z∈vertex F then 0 else
      scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
      (quotientFrequencyTable (n-8) (oppositeRankTable 8 eightVariableOppositeCost)) b 2 := by
  obtain ⟨c,base⟩ := unmaskedOppositeRows
  obtain ⟨b,lift⟩ := scalarPiece_nonzeroQuotientRows 8 n c
  refine ⟨b,?_⟩
  intro k _ _ F ψ char geo cod model nt
  obtain ⟨eff,G,L,onto,eq,geoG,modelG⟩ := residueQuotient char geo model
  have table := base k G ψ char geoG.1 ((singularCodim_surjectiveQuotient_of_pullback L onto eq 3).mp cod) modelG nt
  rw [surjectiveQuotient_vertex_of_effective L onto G eq eff,eq]
  simpa only [Set.preimage_univ,SetLike.mem_coe,LinearMap.mem_ker] using
    lift k L onto ψ nt G Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) 2 _ (by norm_num) table

/-- Original displacement support for any number of vertex coordinates.
On either affine translate of any deleted hyperplane constant differences
force membership in this same bounded codimension-four locus. -/
theorem originalEndpointSupport (n : ℕ) : ∃ b : ℕ,∀ (k : Type) [Field k] [Fintype k]
    (F : Poly k n),3<ringChar k → geoForm 3 F → singularCodim F 3 → exceptionalFour (geometric F) →
    let S := {h | (hessian (geometric F) h).rank≤2}
    complexity S b ∧ codimAtLeast S 4 ∧ ∀ (J : Submodule (Alg k) (Vec (Alg k) n)),
      finrank (Alg k) J+1=n → ∀ (u h : Vec (Alg k) n) (c : Alg k),
      (∀ x∈J,eval (u+x+h) (geometric F)-eval (u+x) (geometric F)=c) → h∈S := by
  obtain ⟨b,size⟩ := hessianRankLt_complexity n 3
  refine ⟨b,?_⟩
  intro k _ _ F char geo cod model S
  have high := char.trans_eq (Algebra.ringChar_eq k (Alg k))
  have nz (i : ℕ) (lo : 0 < i) (hi : i≤3) : (i:Alg k)≠0 := fun zero ↦
    (hi.trans_lt high).not_ge (Nat.le_of_dvd lo ((ringChar.spec (Alg k) i).mp zero))
  let : NeZero (2:Alg k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:Alg k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  obtain ⟨_,G,L,onto,eq,geoG,shape⟩ := residueQuotient char geo model
  obtain ⟨d,hd,fit⟩ := (singularCodim_surjectiveQuotient_of_pullback L onto eq 3).mp cod
  obtain rfl : d=4 := by omega
  have gh : (geometric G).IsHomogeneous 3 := geoG.1.map _
  have fh : (geometric F).IsHomogeneous 3 := geo.1.map _
  have cap := (geometricRanks (geometric G) (geoG.1.map _) (by simpa using hd) shape).1
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have sur := geometricQuotient_surjective L onto
  have pull : geometric F=linearPullback P (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have loci : S=P ⁻¹' {x | (hessian (geometric G) x).rank≤2} := by
    ext h
    change (hessian (geometric F) h).rank≤2 ↔ _
    rw [pull,cubicHessian_rank_surjectivePullback P sur gh]
    rfl
  exact ⟨by simpa only [S,Nat.lt_succ_iff] using size (Alg k) (geometric F) fh,
    loci ▸ codimAtLeast_surjectivePreimage P sur cap,
    fun J rank u h c same ↦ MovingEightOpposite.affine_translation_rank (geo.1.map _) J rank u h c same⟩

end DimensionGrowth.ExceptionalFour
