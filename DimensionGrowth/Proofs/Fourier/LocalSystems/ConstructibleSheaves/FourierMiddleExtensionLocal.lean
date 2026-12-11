/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierMiddleExtensionBoundary
import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactBoundaryPullback

/-! Comparing the finite stalks of middle extensions on pointed étale
neighbourhoods of the missing points. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier
open EtaleBaseChange EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {U W X : Scheme.{0}} {S : Type} [Field S]
    (u : U ⟶ W) [IsOpenImmersion u] (v : W ⟶ X) [IsOpenImmersion v]
local notation "M" => ModuleCat.{0} S

/-- An identification of two systems on the inverse image of an étale
neighbourhood gives an identification of the ordinary direct images on
the whole neighbourhood, including its puncture. -/
def curveDirectImage_onNeighbourhood (F G : Sheaf U.smallEtaleTopology M) (B : W.Etale)
    (e : F.over ((etaleBaseChange u).obj B) ≅ G.over ((etaleBaseChange u).obj B)) :
    ((push u S).obj F).over B ≅ ((push u S).obj G).over B := by
  apply (fullyFaithfulSheafToPresheaf _ M).preimageIso
  exact Functor.isoWhiskerLeft (Over.post (X := B) (etaleBaseChange u)).op
    ((sheafToPresheaf _ M).mapIso e)

/-- The same identification compares the actual direct-image stalks at
the chosen lift of the puncture. -/
def curveDirectImage_stalk {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ W)
    (F G : Sheaf U.smallEtaleTopology M) (B : W.Etale)
    (y : (Scheme.pointSmallEtale s).fiber.obj B)
    (e : F.over ((etaleBaseChange u).obj B) ≅ G.over ((etaleBaseChange u).obj B)) :
    (Scheme.pointSmallEtale s).sheafFiber.obj ((push u S).obj F) ≅
      (Scheme.pointSmallEtale s).sheafFiber.obj ((push u S).obj G) := by
  let Φ := Scheme.pointSmallEtale s
  exact (Φ.presheafFiberOverIso y ((push u S).obj F).obj).symm ≪≫
    (Φ.over y).sheafFiber.mapIso (curveDirectImage_onNeighbourhood u F G B e) ≪≫
      Φ.presheafFiberOverIso y ((push u S).obj G).obj

/-- Local isomorphisms on pointed étale neighbourhoods above each finite
puncture preserve its contribution to the compact first rank. -/
def middleExtension_boundaryStalk {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (F G : Sheaf U.smallEtaleTopology M)
    (localIso : ∀ t : Spec (.of Ω) ⟶ W, t ≫ v = s →
      ∃ (B : W.Etale) (_ : (Scheme.pointSmallEtale t).fiber.obj B),
        Nonempty (F.over ((etaleBaseChange u).obj B) ≅ G.over ((etaleBaseChange u).obj B))) :
    (Scheme.pointSmallEtale s).sheafFiber.obj ((extensionByZero v S).obj ((push u S).obj F)) ≅
      (Scheme.pointSmallEtale s).sheafFiber.obj ((extensionByZero v S).obj ((push u S).obj G)) := by
  classical
  by_cases h : s default ∈ Set.range v
  · have range : Set.range s.base ⊆ Set.range v.base := by
      rintro _ ⟨x,rfl⟩
      exact Subsingleton.elim x default ▸ h
    let t := IsOpenImmersion.lift v s range
    have fac : t ≫ v = s := IsOpenImmersion.lift_fac .. 
    let B := (localIso t fac).choose
    let y := (localIso t fac).choose_spec.choose
    let e := (localIso t fac).choose_spec.choose_spec.some
    rw [← fac]
    exact (extensionByZero_interiorStalk v t).app _ ≪≫ curveDirectImage_stalk u t F G B y e ≪≫
      ((extensionByZero_interiorStalk v t).app _).symm
  · exact (extensionByZero_geometricBoundary v _ s h).iso (extensionByZero_geometricBoundary v _ s h)

/-- Equal first compact ranks on the punctured open and local identifications
at the filled points give equal first compact ranks for the middle extensions. -/
theorem middleExtension_firstRank_eq {K I : Type} [Field K] [IsAlgClosed K] [Fintype I] [Finite S]
    [PreirreducibleSpace U] (p : I → (Spec (.of K) ⟶ X)) [∀ i, IsClosedImmersion (p i)]
    (distinct : Function.Injective fun i ↦ p i default)
    (boundary : ∀ x : X, x ∉ Set.range (u ≫ v) ↔ ∃ i, p i default = x)
    (outer : ∃ x ∈ closure (Set.range (u ≫ v)), x ∉ Set.range v)
    (F G : Sheaf U.smallEtaleTopology M) {T T' : ObjectProperty M}
    (lF : F.IsLocallyConstantIn U.smallEtaleTopology T) (lG : G.IsLocallyConstantIn U.smallEtaleTopology T')
    (fF : Finite ((fourierCompactModuleFunctor (u ≫ v) S 1).obj F))
    (fG : Finite ((fourierCompactModuleFunctor (u ≫ v) S 1).obj G))
    (rank : Module.finrank S ((fourierCompactModuleFunctor (u ≫ v) S 1).obj F) =
      Module.finrank S ((fourierCompactModuleFunctor (u ≫ v) S 1).obj G))
    (loc : ∀ (i : I) (t : Spec (.of K) ⟶ W), t ≫ v = p i →
      ∃ (B : W.Etale) (_ : (Scheme.pointSmallEtale t).fiber.obj B),
        Nonempty (F.over ((etaleBaseChange u).obj B) ≅ G.over ((etaleBaseChange u).obj B))) :
    Module.finrank S ((fourierCompactModuleFunctor v S 1).obj ((push u S).obj F)) =
      Module.finrank S ((fourierCompactModuleFunctor v S 1).obj ((push u S).obj G)) := by
  have eqF := middleExtension_firstRank p u v outer F lF distinct boundary fF
  have eqG := middleExtension_firstRank p u v outer G lG distinct boundary fG
  dsimp only at eqF eqG
  let V (H : Sheaf U.smallEtaleTopology M) (i : I) :=
    ((Scheme.pointSmallEtale (p i)).sheafFiber (A := M)).obj ((extensionByZero v S).obj ((push u S).obj H))
  have stalk : (∑ i, Module.finrank S (V F i)) = ∑ i, Module.finrank S (V G i) :=
    Finset.sum_congr rfl fun i _ ↦ (middleExtension_boundaryStalk u v (p i) F G (loc i)).toLinearEquiv.finrank_eq
  exact Nat.add_left_cancel (eqF.symm.trans (rank.trans eqG) |>.trans (congrArg (· + _) stalk.symm))

end DimensionGrowth.Fourier
