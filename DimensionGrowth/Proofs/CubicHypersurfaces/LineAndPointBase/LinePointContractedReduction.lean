/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedOriginalOpposite
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointReductionCertificate
import all DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointReductionCertificate
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineReductionCertificate
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! Both base alternatives and the nonzero surface fibre are retained
at every good prime. The fibre-dimension tests transport the chosen
large level by comparing the two algebraically closed fields in reverse. -/
public noncomputable section
open Module MvPolynomial NumberField
namespace DimensionGrowth.LinePoint

theorem contractedOutputTests : NormalOutputTests 4 4 (fun _ _ M ↦ contractedSystem M) := by
  classical
  intro R _ Q
  obtain ⟨U,exterior⟩ := outputTests 4 R Q
  obtain ⟨V,single⟩ := singleLine_boundedOutputTests 4 4 R Q
  obtain ⟨W,levels⟩ := outputFibreDimensionTests Q
  refine ⟨(U∪V)∪W,?_⟩
  rintro k l _ _ _ _ α β pattern M N old new ⟨gen,B,two,line,fin,y,ny,large⟩
  obtain ⟨z,eZ,eDim⟩ := levels l k β α (fun a ha ↦ (pattern a (Finset.mem_union_right _ ha)).symm) N M new old y
  have big : ∃ z≠0,2≤affineDim (N.fiber z) := ⟨z,fun h ↦ ny (eZ.mp h),eDim ▸ large⟩
  by_cases extra : (M.base \ linearPoints B).Nonempty
  · obtain ⟨⟨D,dim,on,finite,_⟩,generic⟩ := exterior k l α β
      (fun a ha ↦ pattern a (Finset.mem_union_left _ (Finset.mem_union_left _ ha))) M N old new
      ⟨⟨B,two,line,fin,extra⟩,gen⟩
    exact ⟨generic,D,dim,on,finite,big⟩
  have eq : M.base=linearPoints B := Set.Subset.antisymm
    (fun x hx ↦ by_contra (fun off ↦ extra ⟨x,hx,off⟩)) line
  have cap (w : Vec k 4) : affineDim (M.fiber w)≤(4:ℕ) :=
    (affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ 4)
  obtain ⟨⟨D,dim,on⟩,generic,_⟩ := single k l α β
    (fun a ha ↦ pattern a (Finset.mem_union_left _ (Finset.mem_union_right _ ha))) M N old new
    ⟨⟨B,two,eq⟩,gen,fun w _ ↦ cap w⟩
  exact ⟨generic,D,dim,on ▸ Set.Subset.rfl,on ▸ (by simp),big⟩

/-- A coefficient ideal of norm at most a fixed power of the original
height preserves the same family and the original effective dimension. -/
theorem contractedReductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ d : ℕ,∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T → F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → contractedFamily g →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^d ∧ ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l),
        ρ z≠0 → let G := map ρ F
          geoForm 3 G ∧ effective G=effective g ∧ contractedFamily G :=
  certificateOfTests (fun _ _ M ↦ contractedSystem M) contractedOutputTests K n

end DimensionGrowth.LinePoint
