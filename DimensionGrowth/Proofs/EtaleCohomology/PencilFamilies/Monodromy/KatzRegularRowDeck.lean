/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzCyclicMonodromyCover
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCoverSheets

/-! Right translations of the regular monodromy fibre give deck automorphisms
of the very cover used for the cyclic row. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
namespace DimensionGrowth.Katz
open EllipticArtinSchreier DimensionGrowth.Fourier
attribute [local instance 2000] IrreducibleSpace.connectedSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped IntermediateField in
/-- A connected cover with the regular fibre action of the row extension
is a Galois object on the punctured line. -/
theorem rowCover_isGalois {K : Type} [Field K] {U : Scheme.{0}}
    (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j] [IrreducibleSpace U]
    (E : FiniteGaloisIntermediateField (RatFunc K) (GenericPoint K))
    (Y : FiniteEtaleOver U) [ConnectedSpace Y.left]
    (e : (finiteEtaleFiberFunctor (curveGeometricGenericPoint K j)).obj Y ≃ Gal(E/RatFunc K))
    (act : ∀ (σ : GeometricGroup K) y, e (curveGenericMonodromy K j σ • y) =
      AlgEquiv.restrictNormalHom E σ * e y) : IsGalois Y := by
  let x := curveGeometricGenericPoint K j
  let P := finiteEtaleFiberFunctor x
  have : IsConnected Y := isConnected_of_connectedSpace_left Y
  apply (isGalois_iff_pretransitive (finiteEtaleFiberFintypeFunctor U x) Y).mpr
  constructor
  intro y z
  let g := (e y)⁻¹ * e z
  let right (a : Gal(E/RatFunc K)) (u : P.obj Y) := e.symm (e u * a)
  have lift (a : Gal(E/RatFunc K)) : ∃ t : Y ⟶ Y, ∀ u, P.map t u = right a u := by
    apply exists_hom_of_equivariant
    intro σ u
    obtain ⟨τ,rfl⟩ := curveGenericMonodromy_surjective K j σ
    apply e.injective
    change e (e.symm (_ * a)) = _
    rw [e.apply_symm_apply,act,act]
    exact mul_assoc _ _ _ |>.trans (congrArg (_ * ·) (e.apply_symm_apply _).symm)
  obtain ⟨t,ht⟩ := lift g
  obtain ⟨s,hs⟩ := lift g⁻¹
  have comp (a b : Gal(E/RatFunc K)) (u v : Y ⟶ Y) (h : a * b = 1)
      (hu : ∀ w, P.map u w = right a w) (hv : ∀ w, P.map v w = right b w) : u ≫ v = 𝟙 _ := by
    apply finiteEtaleFiberFunctor_map_injective x
    intro w
    change P.map (u ≫ v) w = P.map (𝟙 Y) w
    rw [Functor.map_comp_apply,hu,hv,Functor.map_id_apply]
    apply e.injective
    simp [right, mul_assoc,h]
  let d : Aut Y := ⟨t,s,comp g g⁻¹ t s (mul_inv_cancel _) ht hs,comp g⁻¹ g s t (inv_mul_cancel _) hs ht⟩
  refine ⟨d,?_⟩
  change P.map t y = z
  rw [ht]
  apply e.injective
  simp [right,g]

end DimensionGrowth.Katz
