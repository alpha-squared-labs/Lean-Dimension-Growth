/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilTwistedDualTower
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilTwistedDualLimit

/-! At every smooth parameter, the maps on the geometric stalks of the
twisted dual are precisely the maps defining the integral twisted Tate
dual. This comparison uses inverse limits after taking the stalks. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial WeierstrassCurve
open scoped Classical TensorProduct WeierstrassCurve DimensionGrowth.EllipticArtinSchreier
namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleLinearHom EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients

variable {k K F Ω : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
  [NeZero (2:K)] [NeZero (3:K)] [Field F] [Algebra K F] [Algebra k F] [IsScalarTower k K F]
  [Field Ω] [Algebra F Ω] [IsSepClosed Ω] [Algebra k Ω] [IsScalarTower k F Ω]
  (m d e : K) (t : F) (f : FixedSquareEllipticOpen.Ring m d e →+* F)
  (over : f.comp (algebraMap K[X] (FixedSquareEllipticOpen.Ring m d e)) = eval₂RingHom (algebraMap K F) t)
  {z : Ω} (root : z ^ Fintype.card k - z = algebraMap F Ω t)
local notation "Φ" => AffineEtaleStalk.geometricPoint (Ω := Ω) f
local notation "V" => QuarticDoubleCover.curve (fixedSquareDoubleCover (algebraMap K F m)
  (algebraMap K F d) (algebraMap K F e) t)
local notation "P" => WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine (V⁄Ω))
local notation "D" j => torsionTwistedDual m d e j k
local notation "T" j => torsionModuleSheaf m d e j
local notation "Q" j => levelSheaf (k := k) (parameter m d e) (parameterCover_etale_over k m d e) j
local notation "C" j => torsionTwistedDualStalk m d e j t f over root
local notation "b" j => fibreModuleStalk (L := Ω) m d e j (algebraMap K F) t f over
local notation "c" j => finiteLineEvaluation m d e j t f over root
local notation "h" j => reduce k (Nat.le_succ j)

abbrev twistedDualStalkReduction (n : ℕ) :=
  semilinearStalkMap (h n) (torsionTwistedDualReduction k m d e n) (Φ)

/-- Evaluation after actual sheaf reduction at the double of an
arbitrary original torsion point. -/
theorem twistedDualStalkReduction_evaluate (n : ℕ) (v : EtaleLinearHom.fibre (Φ) (D (n+1)))
    (y : TwoLevel P (n+1)) :
    (C n) (twistedDualStalkReduction (k := k) (Ω := Ω) m d e f n v) (doubleAdd P n y) =
      (h n) ((C (n+1)) v y) := by
  obtain ⟨x,rfl⟩ := (b (n+1)).surjective y
  let w := semilinearStalkMap (EllipticHalving.levelReduction n) (torsionModuleReduction m d e n) (Φ) x
  let v' := twistedDualStalkReduction (k := k) (Ω := Ω) m d e f n v
  have dbl := fibreModuleStalk_reduction m d e n (algebraMap K F) t f over x
  let value := fibreHomMap _ (Q (n+1)) (Φ) v
    ((tensorStalk _ (Level k (n+1)) (T (n+1)) (Φ)).symm (1 ⊗ₜ x))
  calc
    _ = (C n) v' ((b n) w) := congrArg ((C n) v') dbl.symm
    _ = _ := stalkFunctional_apply (T n) (Q n) (torsionModuleSheaf_rankTwo m d e n)
      (Φ) (b n) (c n) v' w
    _ = (c n) (semilinearStalkMap (h n) (pencilCharacterReduction (k := k) m d e n) (Φ) value) :=
      congrArg (c n) (twistedDualReduction_tensor k m d e n (Φ) v x)
    _ = (h n) ((c (n+1)) value) := finiteLineEvaluation_reduction m d e n t f over root value
    _ = _ := congrArg (h n) (stalkFunctional_apply (T (n+1)) (Q (n+1))
      (torsionModuleSheaf_rankTwo m d e (n+1)) (Φ) (b (n+1)) (c (n+1)) v x).symm

/-- The integral module used for the closed and generic Galois actions
is exactly the product submodule cut out by the actual stalk maps. -/
theorem mem_coherentDualGerms_iff_stalkReduction (basis : CompatibleTateBases P)
    (v : ∀ n, integralGermLevel (k := k) (Ω := Ω) m d e f n) :
    v ∈ coherentDualGerms m d e t f over root basis ↔
      ∀ n, twistedDualStalkReduction (k := k) (Ω := Ω) m d e f n (v (n+1)) = v n := by
  rw [mem_coherentDualGerms]
  constructor
  · intro compat n
    apply (C n).injective
    apply LinearMap.ext
    intro y
    obtain ⟨a,rfl⟩ := evaluateLevel_onto basis n y
    have dbl : doubleAdd P n (evaluateLevel P (n+1) a) = evaluateLevel P n a := a.property n
    exact (congrArg ((C n) _) dbl.symm).trans
      ((twistedDualStalkReduction_evaluate m d e t f over root n (v (n+1)) _).trans
        ((compat n _).trans (congrArg ((C n) (v n)) dbl)))
  · intro compat n y
    exact (twistedDualStalkReduction_evaluate m d e t f over root n (v (n+1)) y).symm.trans
      (congrArg (fun w ↦ (C n) w (doubleAdd P n y)) (compat n))

end DimensionGrowth.FixedSquareEllipticOpen
