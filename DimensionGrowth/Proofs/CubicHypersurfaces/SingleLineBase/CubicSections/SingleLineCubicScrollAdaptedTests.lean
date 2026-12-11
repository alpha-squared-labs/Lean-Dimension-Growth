/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineSurfaceSquareHeightRemaining
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSpecialization
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization

/-! Coefficient tests for a ternary system in four original active coordinates.
They mark the omitted common direction, the unique ternary base point and
its rank-two Jacobian. The same tests work over algebraically closed residue
fields, without a characteristic-zero Jacobian dimension criterion. -/
@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth.SingleLineCubicScroll

def ternaryRestriction {R : Type} [CommRing R] (P : Poly R 4) : Poly R 3 :=
  aeval (R := R) (Fin.cons 0 (X : Fin 3 → Poly R 3)) P

theorem ternaryRestriction_rename {R : Type} [CommRing R] (P : Poly R 3) :
    ternaryRestriction (rename Fin.succ P)=P := by
  change aeval _ (rename Fin.succ P) = P
  rw [aeval_rename]
  change aeval X P = P
  rw [aeval_X_left]; rfl

theorem ternaryRestriction_map {R k : Type} [CommRing R] [CommRing k] (φ : R →+* k) (P : Poly R 4) :
    map φ (ternaryRestriction P)=ternaryRestriction (map φ P) := by
  rw [ternaryRestriction,map_aeval_eq_aeval_map_map,ternaryRestriction]
  have coords : (fun i : Fin 4 ↦ MvPolynomial.map φ ((Fin.cons 0 X : Vec (Poly R 3) 4) i)) = Fin.cons 0 (X : Fin 3 → Poly k 3) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [coords]

/-- The omitted direction is coordinate zero, the base point in the
three remaining coordinates is the last coordinate point. -/
def adaptedTernary {k : Type} [Field k] (M : NormalForms k 4 4) : Prop :=
  let Q i := ternaryRestriction (M.outputs i)
  (∀ i,rename Fin.succ (Q i)=M.outputs i) ∧
    (∀ y : Vec k 3,(∀ i,eval y (Q i)=0) ↔ y 0=0 ∧ y 1=0) ∧
      (jacobian Q (Pi.single 2 1)).rank=2

/-- The normalized ternary data are preserved by one finite set of
coefficient tests. Solubility of the output and coordinate tests recovers
the full base locus, including its geometric points. -/
theorem adaptedTernary_outputTests : NormalOutputTests 4 4 (fun _ _ M ↦ adaptedTernary M) := by
  intro R _ P
  let Q i := ternaryRestriction (P i)
  let D i := rename Fin.succ (Q i)-P i
  let H := Finset.univ.biUnion (fun i ↦ (D i).support.image (D i).coeff)
  let W := Finset.univ.image Q ∪ {X 0,X 1}
  obtain ⟨B,basis⟩ := polynomialFrame_specialization W
  let J : Matrix (Fin 4) (Fin 3) R := Matrix.of fun i j ↦ eval (Pi.single 2 1) (pderiv j (Q i))
  obtain ⟨A,minor⟩ := determinantFrame_rankTests J 2
  refine ⟨H ∪ B ∪ A,?_⟩
  intro k l _ _ _ _ α β same M N old new adapted
  obtain ⟨omitted,base,rank⟩ := adapted
  have eqQ {L : Type} [Field L] (ρ : R →+* L) (O : NormalForms L 4 4) (h : ∀ i,map ρ (P i)=O.outputs i) (i) :
      map ρ (Q i)=ternaryRestriction (O.outputs i) := (ternaryRestriction_map ρ _).trans (congrArg ternaryRestriction (h i))
  have valJ {L : Type} [Field L] (ρ : R →+* L) (O : NormalForms L 4 4) (h : ∀ i,map ρ (P i)=O.outputs i) :
      J.map ρ=jacobian (fun i ↦ ternaryRestriction (O.outputs i)) (Pi.single 2 1) := by
    ext i j
    change ρ (eval (Pi.single 2 1) (pderiv j (Q i))) = eval (Pi.single 2 1) (pderiv j (ternaryRestriction (O.outputs i)))
    rw [←eqQ ρ O h i,pderiv_map,map_eval]
    have coord : ρ ∘ (Pi.single 2 1 : Vec R 3) = Pi.single 2 1 := by
      funext v
      by_cases hv : v=2 <;> simp [hv]
    rw [coord]
  refine ⟨?_,?_,?_⟩
  · intro i
    have src : map α (D i)=0 := by
      rw [show D i=_ from rfl,map_sub,map_rename,eqQ α M old,old,omitted,sub_self]
    have dst := coefficientTests (D i) α β (fun c hc ↦ same c (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hc⟩)))) src
    rw [show D i=_ from rfl,map_sub,map_rename,eqQ β N new,new,sub_eq_zero] at dst
    exact dst
  · intro y
    obtain ⟨x,pattern⟩ := basis l k β α (fun c hc ↦ (same _ (Finset.mem_union_left _ (Finset.mem_union_right _ hc))).symm) y
    have van (i) : eval y (ternaryRestriction (N.outputs i))=0 ↔ eval x (ternaryRestriction (M.outputs i))=0 := by
      rw [←eqQ β N new i,←eqQ α M old i,eval_map,eval_map]
      exact pattern _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have coord (i : Fin 3) (hi : X i ∈ ({X 0,X 1} : Finset (Poly R 3))) :
        y i=0 ↔ x i=0 := by simpa only [eval₂_X] using pattern _ (Finset.mem_union_right _ hi)
    rw [forall_congr' van,base x,coord 0 (by simp),coord 1 (by simp)]
  · rw [←valJ β N new]
    exact (minor k l α β (fun c hc ↦ same _ (Finset.mem_union_right _ hc))).mp ((valJ α M old) ▸ rank)

end DimensionGrowth.SingleLineCubicScroll
