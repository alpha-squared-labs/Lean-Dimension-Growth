/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticGeometricTorsion
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryEllipticOpen
public import Mathlib.RingTheory.AlgebraTower

/-! Finite étale algebras for the successive primitive two-power levels
over one base ring. The first algebra adjoins the abscissa of a nonzero
two-torsion point. Each subsequent algebra adjoins a tangent slope above
the preceding affine section and carries the actual new section. -/

@[expose] public noncomputable section
open Polynomial
open DimensionGrowth.EllipticQuadraticPointCount (curve rhs)
namespace DimensionGrowth.EllipticHalving

variable {R : Type} [CommRing R]

/-- An affine cover, finite étale and free of the stated degree over
the original base, with its tautological point on the original curve. -/
structure Level (a b c : R) (rank : ℕ) where
  Carrier : Type
  [ring : CommRing Carrier]
  [base : Algebra R Carrier]
  [nontrivial : Nontrivial Carrier]
  [etale : Algebra.Etale R Carrier]
  basis : Nonempty (Module.Basis (Fin rank) R Carrier)
  x : Carrier
  y : Carrier
  onCurve : y^2 = rhs (algebraMap R Carrier a) (algebraMap R Carrier b) (algebraMap R Carrier c) x

attribute [instance] Level.ring Level.base Level.nontrivial Level.etale

theorem nontrivial_adjoin {P : R[X]} (mo : P.Monic) (pos : 0 < P.natDegree) [Nontrivial R] :
    Nontrivial (AdjoinRoot P) := (AdjoinRoot.nontrivial_iff_of_monic mo).mpr
      (by rw [degree_eq_natDegree mo.ne_zero]; exact_mod_cast pos)

def first [Nontrivial R] (a b c : R) (smooth : (curve a b c).IsElliptic) : Level a b c 3 := by
  let P := cubic a b c
  have certificate := cubic_finiteEtale a b c smooth
  refine {Carrier := AdjoinRoot P, ring := inferInstance, base := inferInstance,
          nontrivial := nontrivial_adjoin (cubic_degree a b c).1 (by rw [(cubic_degree a b c).2]; decide),
          etale := certificate.1, basis := certificate.2, x := AdjoinRoot.root P, y := 0, onCurve := ?_}
  rw [zero_pow (by decide : 2 ≠ 0), ← cubic_map_eval]
  exact (AdjoinRoot.eval₂_root P).symm

variable {a b c : R} {rank : ℕ}

def successor (i : R) (half : 2*i=1) (smooth : (curve a b c).IsElliptic) (L : Level a b c rank) :
    Level a b c (rank*4) := by
  let f := algebraMap R L.Carrier
  let P := tangent (f a) (f b) L.x L.y
  let g := AdjoinRoot.of P
  let u := AdjoinRoot.root P
  have hs : (curve (f a) (f b) (f c)).IsElliptic := by rw [← map_curve]; infer_instance
  have hi : 2*f i=1 := by simpa only [map_mul,map_one,map_ofNat] using congrArg f half
  have certificate := tangent_finiteEtale (f a) (f b) (f c) L.x L.y (f i) hi hs L.onCurve
  have et := certificate.1
  have mo := (tangent_degree (f a) (f b) L.x L.y).1
  have pos : 0 < P.natDegree := by rw [(tangent_degree (f a) (f b) L.x L.y).2]; decide
  let z := g (f i)*(u^2-(3*g L.x+g (f a)))
  refine {Carrier := AdjoinRoot P, ring := inferInstance, base := inferInstance,
          nontrivial := nontrivial_adjoin mo pos, etale := Algebra.Etale.comp R L.Carrier (AdjoinRoot P),
          basis := ⟨(L.basis.some.smulTower certificate.2.some).reindex finProdFinEquiv⟩,
          x := g L.x+z, y := u*z-g L.y, onCurve := ?_}
  have eq := (tangent_map_eval g (f a) (f b) L.x L.y u).symm.trans (AdjoinRoot.eval₂_root P)
  have model := congrArg g L.onCurve
  simp only [rhs, map_add, map_pow, map_mul] at model
  have hgi : 2*g (f i)=1 := by simpa only [map_mul, map_one, map_ofNat] using congrArg g hi
  exact (tangent_coordinates (g (f a)) (g (f b)) (g (f c)) (g L.x) (g L.y) u (g (f i))
    hgi model (sub_eq_zero.mp eq)).1

def levelDegree : ℕ → ℕ
  | 0 => 3
  | n+1 => levelDegree n * 4

theorem levelDegree_eq (n : ℕ) : levelDegree n = 3*4^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [levelDegree, ih, pow_succ, mul_assoc]

/-- The primitive level of order 2^(n+1), of degree 3·4^n. -/
def tower [Nontrivial R] (a b c i : R) (half : 2*i=1) (smooth : (curve a b c).IsElliptic) :
    (n : ℕ) → Level a b c (levelDegree n)
  | 0 => first a b c smooth
  | n+1 => successor i half smooth (tower a b c i half smooth n)

end DimensionGrowth.EllipticHalving
