/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputCubeResidualCollinear
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureAxisFlatSupport
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureAxisFlatSupport
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! On collinear endpoint moments the zero shift and vanishing leading
coefficient branches are two polynomial images of twelve parameters. -/
@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.SixOutputCube
open SixOutputPureAxis
variable {k : Type} [Field k]

def cubeChart {R : Type} [CommRing R] (g : R) (moving : Bool) (a : Vec R 12) : Vec R 20 :=
  if moving then
    joined ![a 0,0,a 1,a 0*a 2] (a 3) (a 3*a 2)
      ![-a 4*a 2-g*a 0*(a 2)^3,a 5,a 6,a 4,a 7,a 8] ![a 9,a 10,0,a 11]
  else
    joined ![0,0,a 0,0] (a 1) (a 2) ![a 3,a 4,a 5,a 6,a 7,a 8] ![a 9,a 10,0,a 11]

private theorem cubeChart_map {R E : Type} [CommRing R] [CommRing E] (φ : R →+* E)
    (g : R) (j : Bool) (a : Vec R 12) : φ ∘ cubeChart g j a=cubeChart (φ g) j (φ ∘ a) := by
  cases j <;> simp [cubeChart,map_joined] <;> congr 1 <;> funext i <;> fin_cases i <;> simp

def cubeSupport (g : k) : Set (Vec k 20) := Set.range (cubeChart g true)∪Set.range (cubeChart g false)

theorem cubeSupport_bounds : ∃ b,∀ (k : Type) [Field k] [IsAlgClosed k] (g : k),
    complexity (cubeSupport g) b ∧ codimAtLeast (cubeSupport g) 8 := by
  let P (j : Bool) := cubeChart (C Polynomial.X : Poly (Polynomial ℤ) 12) j X
  let deg := Finset.univ.sup (fun i : Bool × Fin 20 ↦ (P i.1 i.2).totalDegree)
  obtain ⟨b,images⟩ := parametrizedImage_complexity 12 0 20 13 deg
  refine ⟨b+b,?_⟩
  intro k _ _ g
  have chart (j : Bool) : complexity (Set.range (cubeChart g j)) b ∧ codimAtLeast (Set.range (cubeChart g j)) 8 := by
    let φ := Polynomial.eval₂RingHom (Int.castRingHom k) g
    let Q (i : Fin 20) := map φ (P j i)
    have val (x : Vec k 12) (y : Vec k 0) : (fun i ↦ eval (Fin.append x y) (Q i))=cubeChart g j x := by
      have noFree : Fin.append x y=x := funext (Fin.append_left x y)
      simpa [noFree,Q,P,φ,Function.comp_def] using cubeChart_map ((eval (Fin.append x y)).comp (map φ))
        (C Polynomial.X : Poly (Polynomial ℤ) 12) j X
    have eq : Set.range (cubeChart g j)=parametrizedImage (a:=0) Set.univ Q := by
      ext z;constructor
      · rintro ⟨x,rfl⟩;exact ⟨x,Set.mem_univ _,0,val x 0⟩
      · rintro ⟨x,_,y,rfl⟩;exact ⟨x,(val x y).symm⟩
    rw [eq]
    let whole : Chart k 12 := ⟨[],[]⟩
    have cx : complexity (Set.univ : Set (Vec k 12)) 13 :=
      ⟨by decide,[whole],by simp,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩
    refine ⟨images k _ _ cx (fun i ↦ ?_),Or.inr ⟨by decide,(parametrizedImage_dimension (a:=0) Set.univ Q).trans (by simp [affineDim_univ])⟩⟩
    unfold totalDegree
    exact (Finset.sup_mono (support_map_subset φ (P j i))).trans
      (Finset.le_sup (f:=fun t : Bool × Fin 20 ↦ (P t.1 t.2).totalDegree) (Finset.mem_univ (j,i)))
  exact ⟨complexity_union_add (chart true).1 (chart false).1,codimAtLeast_union (chart true).2 (chart false).2⟩

theorem collinear_mem (g : k) (p : Vec k 4) (V U : k) (d : Vec k 6) (l : Vec k 4)
    (hp : p 0≠0) (hy : p 1=0) (hz : l 2=0) (zero : gap (p 0) (p 3) V U=0)
    (flat : quadraticFactor (p 0) (p 3) (correctedC g (p 0) (p 3) (d 0)) (d 3)=0) :
    joined p V U d l∈cubeSupport g := by
  let a : Vec k 12 := ![p 0,p 2,p 3/p 0,V,d 3,d 1,d 2,d 4,d 5,l 0,l 1,l 3]
  have cc : -(d 3)*(p 3/p 0)-g*p 0*(p 3/p 0)^3=d 0 := by
    dsimp [quadraticFactor,correctedC] at flat
    linear_combination -flat
  have uv : V*(p 3/p 0)=U := by
    dsimp [gap] at zero
    field_simp [hp]
    linear_combination -zero
  refine Or.inl ⟨a,?_⟩
  change joined _ _ _ _ _=_
  unfold joined
  apply congrArg₂ Fin.append
  · apply congrArg₂ Fin.append <;> funext i <;> fin_cases i <;> simp [a,hy,field,uv]
  · apply congrArg₂ Fin.append <;> funext i <;> fin_cases i <;> simp [a,hz]; simpa using cc

theorem no_shift_mem (g : k) (p : Vec k 4) (V U : k) (d : Vec k 6) (l : Vec k 4)
    (hp : p 0=0) (hy : p 1=0) (hw : p 3=0) (hz : l 2=0) : joined p V U d l∈cubeSupport g := by
  let a : Vec k 12 := ![p 2,V,U,d 0,d 1,d 2,d 3,d 4,d 5,l 0,l 1,l 3]
  refine Or.inr ⟨a,?_⟩
  change joined _ _ _ _ _=_
  unfold joined
  apply congrArg₂ Fin.append <;> apply congrArg₂ Fin.append <;> funext i <;> fin_cases i <;> simp [a,hp,hy,hw,hz]

theorem cubeSupport_extend {E : Type} [Field E] (φ : k →+* E) (g : k) (x : Vec k 20) (h : x∈cubeSupport g) :
    extendVec φ x∈cubeSupport (φ g) := by
  have chart (j : Bool) (h : x∈Set.range (cubeChart g j)) : extendVec φ x∈Set.range (cubeChart (φ g) j) := by
    obtain ⟨a,rfl⟩ := h;exact ⟨φ ∘ a,(cubeChart_map φ g j a).symm⟩
  exact h.imp (chart true) (chart false)

end DimensionGrowth.SixOutputCube
