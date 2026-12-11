/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularDenseOutputScales
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionStrata
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreEssentialBaseChange

/-! Outside the dense scalar locus only a bounded number of residue-field
scales can contribute to a nonzero binary output. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem outputScales_count : ∃ (b : ℕ) (C : ℝ),∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)]
    (M : Mat k 6),M.IsSymm → ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) →
    quadricZeroCentreTangentEssential M B →
    let η := algebraMap k (Alg k)
    let G := fun i ↦ geometric (B i)
    let U := outputScales (quadricZeroCentreShiftPolynomials (M.map η) G) (quadricZeroCentreRestriction G)
    ∃ T : Set (Vec (Alg k) (9+6)),complexity T b ∧ codimAtLeast T 7 ∧
      ∀ z∉T,CardBound {u : k | (fun _ : Fin 1 ↦ η u)∈U z} C := by
  obtain ⟨d,incidence⟩ := outputScales_complexity
  obtain ⟨b,size⟩ := fibreDimensionStratum_complexity 15 1 d 1
  obtain ⟨C,count⟩ := finiteFieldConstructible_count d 1
  refine ⟨b,C,?_⟩
  intro k _ _ _ M sym B hb ess η G U
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero η).mpr (NeZero.ne (2:k))⟩
  let D := quadricZeroCentreShiftPolynomials (M.map η) G
  let Q := quadricZeroCentreRestriction G
  have hG (i) : (G i).IsHomogeneous 2 := (hb i).map η
  have cx := incidence (Alg k) D Q (fun i ↦ (quadricZeroCentre_shiftPolynomials_homogeneous _ G hG i).totalDegree_le)
    (fun i ↦ (homogeneous_linearPullback _ (hG i)).totalDegree_le)
  let R := {x : Vec (Alg k) (15+1) | back (m:=15) x∈U (front x)}
  have fibre (z : Vec (Alg k) 15) : {u : Vec (Alg k) 1 | Fin.append z u∈R}=U z := by
    ext u
    change back (m:=15) (Fin.append z u)∈U (front (Fin.append z u)) ↔ _
    rw [show back (Fin.append z u)=u from funext (Fin.append_right z u),
      show front (Fin.append z u)=z from funext (Fin.append_left z u)]
  let T := {z | (U z).Nonempty ∧ affineDim (U z)=1}
  have ct : complexity T b := by simpa only [fibre,Nat.cast_one] using size (Alg k) R cx
  have cd := denseOutputScales_codim (M.map η) (sym.map _) G hG (quadricZeroCentre_tangentEssential_geometric M B ess)
  refine ⟨T,ct,cd,?_⟩
  intro z off
  have small : dimAtMost (U z) 0 := by
    rcases (U z).eq_empty_or_nonempty with empty|inf
    · exact Or.inl empty
    have le := (affineDim_mono (Set.subset_univ (U z))).trans_eq (affineDim_univ 1)
    rcases (dimAtMost_of_affineDim_le (U z) le) with empty|⟨j,val,low⟩
    · exact Or.inl empty
    have less : j=0 := by
      by_contra ne
      have one : j=1 := by omega
      exact off ⟨inf,by simpa only [one,Nat.cast_one] using val⟩
    exact Or.inr ⟨j,val,by omega⟩
  have cnt := count k (U z) 0 (fibre z ▸ complexity.fibre cx z) small
  let S := {u : k | (fun _ : Fin 1 ↦ η u)∈U z}
  have card := Set.ncard_le_ncard_of_injOn (fun u : k ↦ fun _ : Fin 1 ↦ u)
    (show Set.MapsTo _ S {a : Vec k 1 | geomGrid (U z) a} from fun _ h ↦ h)
    (show Set.InjOn _ S from fun _ _ _ _ eq ↦ congrFun eq 0) cnt.1
  exact ⟨Set.toFinite _,((Nat.cast_le (α:=ℝ)).mpr card).trans (by simpa using cnt.2)⟩

end DimensionGrowth.NineRegular
