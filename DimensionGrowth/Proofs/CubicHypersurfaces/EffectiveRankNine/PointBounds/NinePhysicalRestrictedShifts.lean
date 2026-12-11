/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalMask
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalMask
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilFrequencyCoordinates
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport

/-! For a displacement set of codimension two, the degree-eleven
Fourier support has two additional conditions on the frequency. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open MaskedRay Pencil

theorem ninePhysical_restrictedHighSupport :
    ∃ (D p₀ A : ℕ),∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (U : Submodule k (Vec k 9)),finrank k U≤7 →
      ∀ (ψ : AddChar k ℂ),ψ≠1 →
      ∃ (T : Set (Vec (Alg k) (9+9))) (S : Vec (Alg k) (9+9) → Set (Vec (Alg k) 2)),
        complexity T 38 ∧ codimAtLeast T 2 ∧ (∀ z : Vec k (9+9),front (n:=9) z∈U → geomGrid T z) ∧
        complexity (joint S) D ∧ (∀ a,codimAtLeast {z | a∈S z} 4) ∧
        ∀ (z : Vec k (9+9)) (s : Vec k 2),front (n:=9) z∈U → ¬geomGrid (S (extendVec (algebraMap k (Alg k)) z)) s →
          ‖quadricPhysicalPair F ψ (front (n:=9) z) (back (m:=9) z) s‖≤A*residueSize k^(5:ℝ) := by
  obtain ⟨b,sized⟩ := physicalSize 6
  obtain ⟨e,p,A,high⟩ := physicalHighSupport 9 11 b (by decide) (by decide)
  let d := 20+e
  refine ⟨40+d+40*d,p,A,?_⟩
  intro k _ _ char F hom U rank ψ nt
  let K := Alg k
  let Z : Set (Vec K 9) := baseSpace U
  have cZ : complexity Z 20 := quadricZeroCentre_linearSpace_complexity _
  have dimZ : dimAtMost Z 7 := Or.inr ⟨_,subspace_affineDim _,by rw [baseSpace_finrank];exact_mod_cast rank⟩
  let g := LinearMap.funLeft K K (fun i : Fin 9 ↦ i.castAdd 9)
  let f := LinearMap.funLeft K K (fun i : Fin 9 ↦ (i.castAdd 9).castAdd 2)
  let T := g ⁻¹' Z
  have ct : complexity T 38 := complexity_linearPullback g cZ
  have dimT := incidence_dimension_over_head (m:=9) (n:=9) (a:=7) (d:=9) T ct Z dimZ (fun _ hz ↦ hz)
    (fun _ ↦ dimAtMost_subset (Set.subset_univ _) (dimAtMost_of_affineDim_le _ (affineDim_univ 9).le))
  have grid (z : Vec k (9+9)) (on : front (n:=9) z∈U) : geomGrid T z := by
    change front (n:=9) z∈planeFieldPoints k (baseSpace U)
    rwa [show planeFieldPoints k (baseSpace U)=U from planeFieldPoints_extension U]
  obtain ⟨E,ce,slices,off⟩ := high k char 11 (physical (N:=6) F) ψ nt (sized k F hom) (physicalFinite F)
  let S (z : Vec K (9+9)) := {a : Vec K 2 | z∈T ∧ a∈physicalScalarFibre (n:=9) E z}
  obtain ⟨cj,_⟩ := physicalScalarFibre_support (by decide : 2≤9) E ce slices
  have eq : joint S=(f ⁻¹' Z) ∩ joint (physicalScalarFibre (n:=9) E) := by ext;rfl
  have cs : complexity (joint S) (40+d+40*d) := eq ▸ (complexity_linearPullback f cZ).inter cj
  refine ⟨T,S,ct,Or.inr ⟨by decide,affineDim_le_of_dimAtMost dimT⟩,grid,cs,?_,?_⟩
  · intro a
    let regroup := assocBlocks (K:=K) 2 9 9
    let Y := {z : Vec K (9+9) | regroup (Fin.append a z)∈E}
    have read (z : Vec K (9+9)) : regroup (Fin.append a z)=Fin.append (Fin.append a (front (n:=9) z)) (back (m:=9) z) := by
      change Fin.append (Fin.append (front (n:=18) (Fin.append a z)) (front (n:=9) (back (m:=2) (Fin.append a z)))) (back (m:=9) (back (m:=2) (Fin.append a z)))=_
      simp only [left_append,right_append]
    have cy : complexity Y (20+e) := (complexity_linearPullback regroup ce).fibre a
    have setEq : {z | a∈S z}=T∩Y := by ext z;change _ ↔ _ ∧ regroup (Fin.append a z)∈E;rw [read];rfl
    have dim := incidence_dimension_over_head (m:=9) (n:=9) (a:=7) (d:=7) (T∩Y) (ct.inter cy) Z dimZ
      (fun _ hz ↦ hz.1) (fun h ↦ by
        apply dimAtMost_subset (T:={w | Fin.append (Fin.append a h) w∈E})
        · intro w hit
          have mem := hit.2
          change regroup (Fin.append a (Fin.append h w))∈E at mem
          change Fin.append (Fin.append a h) w∈E
          simpa only [read,left_append,right_append] using mem
        · rcases slices (Fin.append a h) with empty | ⟨_,bound⟩
          · exact Or.inl empty
          · exact dimAtMost_of_affineDim_le _ bound)
    exact setEq ▸ Or.inr ⟨by decide,affineDim_le_of_dimAtMost dim⟩
  intro z s on miss
  by_cases live : s 0*s 1*(s 0+s 1)≠0
  · rw [←physicalTrace F ψ _ _ s live]
    have bound := off (Fin.append (Fin.append s (front (n:=9) z)) (back (m:=9) z))
      (fun hit ↦ miss ⟨grid z on,(physicalScalarFibre_grid (n:=9) E z s).mpr hit⟩)
    simpa only [Nat.reduceSub,Nat.cast_ofNat,show (10:ℝ)/2=5 from by norm_num] using bound
  · rw [quadricPhysicalPair,ite_eq_right live,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end DimensionGrowth
