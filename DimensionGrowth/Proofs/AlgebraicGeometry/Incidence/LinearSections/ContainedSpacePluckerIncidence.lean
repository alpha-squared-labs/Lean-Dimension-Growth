/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightIncidence
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.PlaneChartHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TangentQuadricSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.PluckerCoordinates

/-! Integer equations for a linear space contained in a cubic. One
additional coordinate records any prescribed Plücker minor, so the
same finite-coordinate elimination controls its original height. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {r s n : ℕ}

def containedSpaceFrame {R : Type} [CommRing R] (e : Fin r ⊕ Fin s ≃ Fin n) (w : Vec R (r*s)) :
    Matrix (Fin r) (Fin n) R := Matrix.of fun i ↦
  Sum.elim ((1 : Mat R r) i) (fun j ↦ w (finProdFinEquiv (i,j))) ∘ e.symm

theorem containedSpaceFrame_map {R L : Type} [CommRing R] [CommRing L] (φ : R →+* L)
    (e : Fin r ⊕ Fin s ≃ Fin n) (w : Vec R (r*s)) :
    (containedSpaceFrame e w).map φ=containedSpaceFrame e (φ ∘ w) := by
  ext i j
  obtain ⟨j,rfl⟩ := e.surjective j
  cases j <;> simp [containedSpaceFrame,Matrix.one_apply,apply_ite φ]

theorem containedSpaceFrame_value {k : Type} [Field k] (e : Fin r ⊕ Fin s ≃ Fin n) (w : Vec k (r*s))
    (h : Vec k r) : h ᵥ* containedSpaceFrame e w=chartSectionMap e w h := by
  funext j
  obtain ⟨j,rfl⟩ := e.surjective j
  cases j <;> simp [containedSpaceFrame,chartSectionMap,chartVector,vecMul,dotProduct,entryMatrix,Matrix.one_apply]

/-- The ordered minor tuple of the chart basis gives exactly the
relative Plücker height. -/
theorem containedSpaceFrame_height {K : Type} [Field K] [NumberField K] (e : Fin r ⊕ Fin s ≃ Fin n)
    (w : Vec K (r*s)) :
    planeHeight (chartSectionMap e w).range=Height.mulHeight (rowMinor (containedSpaceFrame e w)) := by
  let J := chartSectionMap e w
  let E := LinearEquiv.ofInjective J (chartSectionMap_injective e w)
  let b := (Pi.basisFun K (Fin r)).map E
  rw [planeHeight_eq_basisMinors _ b]
  apply congrArg (fun M : Matrix (Fin r) (Fin n) K ↦ Height.mulHeight (rowMinor M))
  ext i j
  change J (Pi.basisFun K (Fin r) i) j=_
  rw [show J (Pi.basisFun K (Fin r) i)=(Pi.basisFun K (Fin r) i) ᵥ* containedSpaceFrame e w from
    (containedSpaceFrame_value ..).symm,Pi.basisFun_apply,single_one_vecMul]
  rfl

def containedSpaceGridValue {R : Type} [CommRing R] (e : Fin r ⊕ Fin s ≃ Fin n)
    (t : Vec R (FlagParameters n)) (w : Vec R (r*s)) (u : Fin r → Fin 4) : R :=
  eval ((fun i ↦ ((u i).val:R)) ᵥ* containedSpaceFrame e w) (flagCubicModel t)

private theorem containedSpaceGridValue_map {R L : Type} [CommRing R] [CommRing L] (φ : R →+* L)
    (e : Fin r ⊕ Fin s ≃ Fin n) (t : Vec R (FlagParameters n)) (w : Vec R (r*s)) (u : Fin r → Fin 4) :
    φ (containedSpaceGridValue e t w u)=containedSpaceGridValue e (φ ∘ t) (φ ∘ w) u := by
  simp only [containedSpaceGridValue,MvPolynomial.map_eval,flagCubicModel_map]
  apply congrArg (fun v : Vec L n ↦ eval v (flagCubicModel (φ ∘ t)))
  funext i
  have grid : φ ∘ (fun j ↦ ((u j).val:R))=(fun j ↦ ((u j).val:L)) := funext fun j ↦ map_natCast φ _
  simpa only [containedSpaceFrame_map,grid,Function.comp_apply] using
    φ.map_vecMul (containedSpaceFrame e w) (fun j ↦ ((u j).val:R)) i

def containedSpaceMinorEquations (e : Fin r ⊕ Fin s ≃ Fin n) (c : Fin r → Fin n) :
    List (Poly ℤ (FlagParameters n+(r*s+1))) :=
  let t := X ∘ Fin.castAdd (r*s+1)
  let z := X ∘ Fin.natAdd (FlagParameters n)
  (z (Fin.last (r*s))-rowMinor (containedSpaceFrame e (Fin.init z)) c) ::
    Finset.univ.toList.map (containedSpaceGridValue e t (Fin.init z))

/-- The integer witness system describes every point of the original
Grassmann chart. No coordinates of the plane enter its parameters. -/
theorem containedSpaceMinor_incidence {k : Type} [Field k] [CharZero k] (e : Fin r ⊕ Fin s ≃ Fin n)
    (c : Fin r → Fin n) (t : Vec k (FlagParameters n)) (z : Vec k (r*s+1))
    (hom : (flagCubicModel (n:=n) t).IsHomogeneous 3) :
    z∈incidenceFibre (containedSpaceMinorEquations e c) [] t ↔
      z (Fin.last (r*s))=rowMinor (containedSpaceFrame e (Fin.init z)) c ∧
      ∀ y∈(chartSectionMap e (Fin.init z)).range, eval y (flagCubicModel t)=0 := by
  let φ := eval₂Hom (Int.castRingHom k) (Fin.append t z)
  let t₀ : Vec (Poly ℤ (FlagParameters n+(r*s+1))) (FlagParameters n) := X ∘ Fin.castAdd (r*s+1)
  let z₀ : Vec (Poly ℤ (FlagParameters n+(r*s+1))) (r*s+1) := X ∘ Fin.natAdd (FlagParameters n)
  have params : φ ∘ t₀=t := by ext i; simp [φ,t₀]
  have witness : φ ∘ z₀=z := by ext i; simp [φ,z₀]
  have frame : φ ∘ Fin.init z₀ = Fin.init z := funext fun i ↦ congrFun witness i.castSucc
  change ((∀ f∈containedSpaceMinorEquations e c, φ f=0) ∧ ∀ f∈([] : List _), φ f≠0) ↔ _
  simp only [containedSpaceMinorEquations,List.forall_mem_cons,List.forall_mem_map,Finset.mem_toList,
    Finset.mem_univ,true_implies,List.not_mem_nil,false_implies,implies_true,and_true]
  change (φ (z₀ (Fin.last (r*s))-rowMinor (containedSpaceFrame e (Fin.init z₀)) c)=0 ∧
    ∀ u : Fin r → Fin 4, φ (containedSpaceGridValue e t₀ (Fin.init z₀) u)=0) ↔ _
  simp only [map_sub,←rowMinor_map,containedSpaceFrame_map,frame,containedSpaceGridValue_map,params,sub_eq_zero,
    show φ (z₀ (Fin.last (r*s)))=z (Fin.last (r*s)) from congrFun witness _]
  apply and_congr_right
  intro _
  let J := chartSectionMap e (Fin.init z)
  let G := flagCubicModel (n:=n) t
  have test (u : Fin r → Fin 4) : containedSpaceGridValue e t (Fin.init z) u=eval (J (fun i ↦ ((u i).val:k))) G :=
    congrArg (fun y ↦ eval y G) (containedSpaceFrame_value ..)
  constructor
  · intro all y hy
    obtain ⟨x,rfl⟩ := hy
    rw [←eval_linearPullback]
    suffices linearPullback J G=0 by rw [this,map_zero]
    by_contra nz
    obtain ⟨u,hu⟩ := boundedPolynomialValue _ nz (homogeneous_linearPullback J hom).totalDegree_le
    exact hu ((eval_linearPullback J _ G).trans ((test u).symm.trans (all u)))
  · exact fun van u ↦ (test u).trans (van _ (J.mem_range_self _))

end DimensionGrowth
