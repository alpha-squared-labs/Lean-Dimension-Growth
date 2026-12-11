/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarInfinityDirections
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankOneHessianDirections
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.HessianRankLocus

/-! Displacement geometry of the polar estimates in singular codimension at least five and the
polar pencil estimates in singular codimension four over every field of characteristic zero, in
the original number of variables. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem polarCodim_subset {k : Type} [Field k] {n j : ℕ} {S T : Set (Vec k n)}
    (sub : S⊆T) (ht : codimAtLeast T j) : codimAtLeast S j := by
  rcases ht with h | ⟨fit,cap⟩
  · exact Or.inl (Set.subset_empty_iff.mp (h ▸ sub))
  · exact Or.inr ⟨fit,(affineDim_mono sub).trans cap⟩

theorem cubicHessianOnZero_codim {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n e c : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (sing : affineDim (singularCone F) ≤ e)
    (ambient : c+e+1=n) (r : ℕ) (positive : 0<r) :
    codimAtLeast {h | eval h F=0 ∧ (hessian F h).rank≤r} (c+2-r) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  refine Or.inr ⟨by omega,?_⟩
  by_cases large : c+2≤s+1
  · rw [Nat.sub_eq_zero_of_le large,Nat.sub_zero]
    exact (affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ n)
  rw [show n-(c+2-(s+1))=e+s by omega]
  exact cubicHessianOnZero_dimension hom sing s

/-- `Claim.codimFourShifts`, including the cubic cut on every Hessian rank stratum, the
rank-one locus, and both polar fibre jumps. -/
theorem codimFourShifts_geometry : Claim.codimFourShifts := by
  intro K _ _ n b F hn ambient geo cod vertexDim G
  obtain ⟨e,dim,arith⟩ := cod
  have eq : e=b+1 := by omega
  have sing : affineDim (singularCone G)≤↑(b+1) := eq ▸ dim.le
  have one := codimFour_rankOneHessian geo.1 ⟨e,dim,arith⟩ ambient vertexDim
  refine ⟨fun r ↦ ⟨geometricHessianRank_codim geo.1 ⟨e,dim,arith⟩ r,?_⟩,
    polarCodim_subset (fun _ h ↦ h.le) one,polarInfinity_firstCodim (geo.1.map _) sing (by omega),?_⟩
  · by_cases pos : 0<r
    · exact cubicHessianOnZero_codim (c:=4) (geo.1.map _) sing (by omega) r pos
    · have eqr : r=0 := by omega
      subst r
      exact polarCodim_subset (fun x hx ↦ hx.2.trans (by decide)) one
  · exact polarInfinity_higherCodim (t:=2) (geo.1.map _) sing (by decide) (by omega)

/-- Displacement strata in the six-direction slice in high singular codimension. The bounds also
hold for the locus before vertex displacements are removed. -/
theorem highCodimPolarStrata_geometry : Claim.highCodimPolarStrata := by
  intro K _ _ n c F hn hc geo cod G s
  obtain ⟨e,dim,arith⟩ := cod
  have ambient : 5+(s+1)+1=n := by dsimp [s];omega
  have sing : affineDim (singularCone G)≤↑(s+1) :=
    dim.le.trans (by exact_mod_cast (show e≤s+1 by omega))
  constructor
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    by_cases first : t=1
    · subst t
      exact polarCodim_subset (fun _ h ↦ h.2) (polarInfinity_firstCodim (geo.1.map _) sing (by omega))
    · rw [ite_eq_right_iff.mpr (fun eq ↦ (first eq).elim),show s+t+1=(s+1)+t by omega]
      exact polarCodim_subset (fun _ h ↦ h.2)
        (polarInfinity_higherCodim (geo.1.map _) sing (by omega) (by omega))
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    exact cubicHessianOnZero_codim (geo.1.map _) sing ambient r (by omega)

end DimensionGrowth
