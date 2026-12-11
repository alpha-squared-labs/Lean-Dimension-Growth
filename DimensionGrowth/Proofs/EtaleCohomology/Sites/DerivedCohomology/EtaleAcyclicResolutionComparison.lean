/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.Algebra.Homology.Embedding.MapExtend
public import StacksFrontier.Homology.KFlat.Bifunctor
public import TauCeti.Algebra.Homology.HomologicalComplex.Acyclic
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
/-! An additive functor exact on a class of objects preserves
quasi-isomorphisms of bounded-below complexes in that class. The mapping
cone has terms in the class and is acyclic before applying the functor. -/

@[expose] public noncomputable section
open CategoryTheory Limits ZeroObject HomologicalComplex CochainComplex
namespace DimensionGrowth.EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (G : C ⥤ D) [G.Additive] (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
  (zeroP : P (0 : C)) (sumP : ∀ (X Y : C), P X → P Y → P (X ⊞ Y))
  (quotP : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃)
  (exactP : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₂ → (S.map G).ShortExact)
include zeroP sumP quotP exactP in
theorem map_quasiIso_on_acyclicClass {K L : CochainComplex C ℕ} (f : K ⟶ L) [QuasiIso f]
    (hK : ∀ n, P (K.X n)) (hL : ∀ n, P (L.X n)) :
    QuasiIso ((G.mapHomologicalComplex _).map f) := by
  let e := ComplexShape.embeddingUpNat
  let u := extendMap f e
  have extP (A : CochainComplex C ℕ) (hA : ∀ n, P (A.X n)) (j : ℤ) : P ((A.extend e).X j) := by
    by_cases hj : ∃ n, e.f n = j
    · obtain ⟨n,hn⟩ := hj
      exact P.prop_of_iso (A.extendXIso e hn).symm (hA n)
    · exact P.prop_of_iso ((isZero_zero C).iso (A.isZero_extend_X e j (fun n h ↦ hj ⟨n,h⟩))) zeroP
  have terms (j : ℤ) : P ((mappingCone u).X j) :=
    P.prop_of_iso (homotopyCofiber.XIsoBiprod u j (j+1) rfl).symm
      (sumP _ _ (extP K hK _) (extP L hL _))
  have : (mappingCone u).IsStrictlyGE (-1) := isStrictlyGE_mappingCone u 0 0 (-1)
  have ac := HomologicalComplex.Acyclic.map_of_shortExact_of_isStrictlyGE G P quotP exactP (-1)
    ((KFlatBifunctor.quasiIso_iff_acyclic_mappingCone u).1 (inferInstanceAs (QuasiIso (extendMap f e)))) terms
  have hu : QuasiIso ((G.mapHomologicalComplex _).map u) :=
    (KFlatBifunctor.quasiIso_iff_acyclic_mappingCone _).2 (fun i ↦ (ac i).of_iso (mappingCone.mapHomologicalComplexIso u G))
  have hc : QuasiIso ((G.mapHomologicalComplex _).map u ≫ (mapExtendIso G L e).hom) := inferInstance
  change QuasiIso ((G.mapHomologicalComplex _).map (extendMap f e) ≫ _) at hc
  rw [mapExtendIso_hom_naturality] at hc
  exact (quasiIso_extendMap_iff _ e).1 (quasiIso_of_comp_left (mapExtendIso G K e).hom _)
end DimensionGrowth.EtaleBaseChange
