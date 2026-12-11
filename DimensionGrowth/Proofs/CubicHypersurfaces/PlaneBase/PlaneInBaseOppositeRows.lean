/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseOppositeStrata
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseFiniteFibres
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeEndpoints
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointRows
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback

/-! Opposite-scalar Fourier rows and the support of the exceptional translated
endpoints for `Claim.planeInBase` at scale one third over the original residue field. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

/-- The displacement cost before the dual equations for the quadratic sum. -/
def planeBase_oppositeCost (r : ℕ) : ℕ :=
  if r ≤ 2 then 3 else if r ≤ 4 then 1 else 0

/-- Every row, including the extra dual equation for a full even-rank
scalar sum, satisfies the arithmetic test at scale one third. -/
theorem planeBase_oppositeThird :
    ∀ a∈oppositeRankTable 8 planeBase_oppositeCost, 4*a.1-a.2≤14 := by
  intro a mem
  rcases oppositeRankTable_mem mem with rfl | ⟨r,f,pos,lim,par,rfl⟩
  · norm_num
  · interval_cases r <;> cases f <;> norm_num [planeBase_oppositeCost] at *
    exact (by decide : ¬ Even 3) par

/-- A uniform complexity bound for all the opposite-scalar rows of `Claim.planeInBase`.
Only the two low-rank loci have to be estimated on the geometric
displacement space. The amplitude constant is two. -/
theorem planeBase_effectiveRankRows (gauss : Claim.quadraticAndScalarSums) :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 8) (ψ : AddChar k ℂ), F.IsHomogeneous 3 → effective F=8 →
      ψ≠1 → ringChar k≠2 →
      codimAtLeast {h | (hessian (geometric F) h).rank≤2} 3 →
      codimAtLeast {h | (hessian (geometric F) h).rank≤4} 1 →
      rows (fun z : Vec k (8+8) ↦ if front z=0 then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
        (oppositeRankTable 8 planeBase_oppositeCost) b 2 := by
  obtain ⟨b,_,use⟩ := oppositeCubic_rankRows gauss 8 planeBase_oppositeCost
    (fun r _ ↦ by unfold planeBase_oppositeCost; split <;> first | decide | split <;> decide)
  refine ⟨b,?_⟩
  intro k _ _ _ _ F ψ hom eff nt odd low mid
  have costs (r : ℕ) : codimAtLeast {h | h∉(⊥ : Submodule (Alg k) (Vec (Alg k) 8)) ∧
      (hessian (geometric F) h).rank=r} (planeBase_oppositeCost r) := by
    unfold planeBase_oppositeCost
    split_ifs with two four
    · exact codim_subset (fun _ h ↦ h.2.le.trans two) low le_rfl
    · exact codim_subset (fun _ h ↦ h.2.le.trans four) mid le_rfl
    · exact Or.inr ⟨by decide,(affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ _)⟩
  let φ := algebraMap k (Alg k)
  have origin (h : Vec k 8) : geomGrid (⊥ : Submodule (Alg k) (Vec (Alg k) 8)) h ↔ h=0 := by
    change extendVec φ h=0 ↔ _
    exact ⟨fun eq ↦ funext fun i ↦ φ.injective ((congrFun eq i).trans φ.map_zero.symm),
      fun eq ↦ by ext; simp [eq,extendVec]⟩
  simpa only [origin] using use k F ψ ⊥ hom eff nt odd costs

private theorem planeBase_geometricOppositeRanks {k : Type} [Field k] [NeZero (2:Alg k)] [NeZero (3:Alg k)]
    (F : Poly k 8) (hom : F.IsHomogeneous 3) (sing : affineDim (singularCone (geometric F))=4)
    (shape : geomNormal F 4 4 fun M ↦ containsPlane M.base) :
    codimAtLeast {h | (hessian (geometric F) h).rank≤2} 3 ∧ codimAtLeast {h | (hessian (geometric F) h).rank≤4} 1 := by
  obtain ⟨M,⟨L,sur,form⟩,plane⟩ := shape
  obtain ⟨y,e,ny,values⟩ := (quaternaryPlaneBase_fullSystem M).mp plane
  let K := Alg k
  have dim : finrank K (Vec K 8)=finrank K (Vec K 4 × Vec K 4) := by simp [finrank_prod]
  let A := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr sur,sur⟩
  exact planeBase_oppositeRanks (hom.map _) sing M A form y e ny values

/-- The unmasked opposite-scalar table at theta=1/3, for the original
finite-field polynomial and character in its eight effective variables. -/
theorem planeBase_effectiveOppositeRows (gauss : Claim.quadraticAndScalarSums) : ∃ b : ℕ,∀ (k : Type) [Field k] [Fintype k]
    (F : Poly k 8) (ψ : AddChar k ℂ),3<ringChar k → geoForm 3 F → singularCodim F 3 →
    (geomNormal F 4 4 fun M ↦ containsPlane M.base) → ψ≠1 →
    rows (fun z : Vec k (8+8) ↦ if front z=0 then 0 else
      scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
      (oppositeRankTable 8 planeBase_oppositeCost) b 2 := by
  obtain ⟨b,applyRows⟩ := planeBase_effectiveRankRows gauss
  refine ⟨b,?_⟩
  intro k _ _ F ψ char geo cod model nt
  have nz (i : ℕ) (lo : 0 < i) (hi : i≤3) : (i:k)≠0 := fun zero ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k i).mp zero))
  let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (3:k))⟩
  obtain ⟨d,hd,eq⟩ := cod
  obtain rfl : d=4 := by omega
  obtain ⟨low,mid⟩ := planeBase_geometricOppositeRanks F geo.1 (by simpa using hd) model
  exact applyRows k F ψ geo.1 (planeBase_residueQuotient F char geo model).1
    nt (by omega) low mid

/-- The unmasked transform off the vertex in all the original coordinates,
including the dual support and the multiplicity of the vertex fibers. -/
theorem planeBase_originalNonvertexOppositeRows (gauss : Claim.quadraticAndScalarSums) (n : ℕ) : ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k]
    (F : Poly k n) (ψ : AddChar k ℂ), 3<ringChar k → geoForm 3 F → singularCodim F 3 →
    (geomNormal F 4 4 fun M ↦ containsPlane M.base) → ψ≠1 →
    rows (fun z : Vec k (n+n) ↦ if front z∈vertex F then 0 else
      scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
      (quotientFrequencyTable (n-8) (oppositeRankTable 8 planeBase_oppositeCost)) b 2 := by
  obtain ⟨c,base⟩ := planeBase_effectiveOppositeRows gauss
  obtain ⟨b,lift⟩ := scalarPiece_nonzeroQuotientRows 8 n c
  refine ⟨b,?_⟩
  intro k _ _ F ψ char geo cod model nt
  obtain ⟨eff,G,L,onto,eq,geoG,modelG⟩ := planeBase_residueQuotient F char geo model
  have table := base k G ψ char geoG ((singularCodim_surjectiveQuotient_of_pullback L onto eq 3).mp cod) modelG nt
  rw [surjectiveQuotient_vertex_of_effective L onto G eq eff,eq]
  simpa only [Set.preimage_univ,SetLike.mem_coe,LinearMap.mem_ker] using
    lift k L onto ψ nt G Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) 2 _ (by norm_num) table

/-- Original displacement support for any number of vertex coordinates.
On either affine translate of any deleted hyperplane constant differences
force membership in this same bounded codimension-three locus. -/
theorem planeBase_originalOppositeSupport (n : ℕ) : ∃ b : ℕ,∀ (k : Type) [Field k] [Fintype k]
    (F : Poly k n),3<ringChar k → geoForm 3 F → singularCodim F 3 → (geomNormal F 4 4 fun M ↦ containsPlane M.base) →
    let S := {h | (hessian (geometric F) h).rank≤2}
    complexity S b ∧ codimAtLeast S 3 ∧ ∀ (J : Submodule (Alg k) (Vec (Alg k) n)),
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
  obtain ⟨_,G,L,onto,eq,geoG,shape⟩ := planeBase_residueQuotient F char geo model
  obtain ⟨d,hd,fit⟩ := (singularCodim_surjectiveQuotient_of_pullback L onto eq 3).mp cod
  obtain rfl : d=4 := by omega
  have gh : (geometric G).IsHomogeneous 3 := geoG.1.map _
  have fh : (geometric F).IsHomogeneous 3 := geo.1.map _
  have cap := (planeBase_geometricOppositeRanks G geoG.1 (by simpa using hd) shape).1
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

end DimensionGrowth
