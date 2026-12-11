/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureAxisFlatSupport
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureAxisFlatSupport
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! The parallel endpoint moments are described by a slope t. On a moving
endpoint the vanishing quadratic coefficient determines the first free
displacement. At a stationary endpoint all six free displacements remain.
Both exceptional sets are images of affine twelve-space. -/
@[expose] public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth.SixOutputDoubleAxis
open SixOutputPureAxis
variable {k E : Type} [Field k] [Field E]

def flatChart {R : Type} [CommRing R] (c d : R) (moving : Bool) (a : Vec R 12) : Vec R 20 :=
  let P := if moving then a 0 else 0
  let Z := a 1
  let t := a 2
  let V := a 3
  let C := if moving then -(c*Z*t^2+d*t^3*P+a 6*t) else a 0
  joined ![P,0,Z,t*P] V (V*t) ![C,a 4,a 5,a 6,a 7,a 8] ![a 9,a 10,c*V*t^2,a 11]

private theorem map_flatChart {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (c d : R) (moving : Bool) (a : Vec R 12) :
    φ ∘ flatChart c d moving a=flatChart (φ c) (φ d) moving (φ ∘ a) := by
  cases moving <;> simp [flatChart,SixOutputPureAxis.map_joined] <;>
    congr 1 <;> funext i <;> fin_cases i <;> simp

def flatSupport (c d : k) : Set (Vec k 20) :=
  Set.range (flatChart c d true) ∪ Set.range (flatChart c d false)

theorem flatSupport_bounds : ∃ B,∀ (k : Type) [Field k] [IsAlgClosed k] (c d : k),
    complexity (flatSupport c d) B ∧ codimAtLeast (flatSupport c d) 8 := by
  let R := Poly ℤ 2
  let P (j : Bool) := flatChart (C (X 0 : R)) (C (X 1 : R)) j (X : Vec (Poly R 12) 12)
  let deg := Finset.univ.sup (fun i : Bool × Fin 20 ↦ (P i.1 i.2).totalDegree)
  obtain ⟨b,images⟩ := parametrizedImage_complexity 12 0 20 13 deg
  refine ⟨b+b,?_⟩
  intro k _ _ c d
  let φ : R →+* k := eval₂Hom (Int.castRingHom k) ![c,d]
  have coeff (i : Fin 2) : φ (X i)=(![c,d] : Vec k 2) i := eval₂_X .. 
  have bounds (j : Bool) : complexity (Set.range (flatChart c d j)) b ∧
      codimAtLeast (Set.range (flatChart c d j)) 8 := by
    let Q (i : Fin 20) := map φ (P j i)
    have val (x : Vec k 12) (y : Vec k 0) : (fun i ↦ eval (Fin.append x y) (Q i))=flatChart c d j x := by
      have noFree : Fin.append x y=x := funext (Fin.append_left x y)
      simpa [noFree,Q,P,Function.comp_def,coeff] using
        map_flatChart ((eval (Fin.append x y)).comp (map φ)) (C (X 0 : R)) (C (X 1 : R)) j (X : Vec (Poly R 12) 12)
    have eq : Set.range (flatChart c d j)=parametrizedImage (a:=0) Set.univ Q := by
      ext z
      constructor
      · rintro ⟨x,rfl⟩; exact ⟨x,Set.mem_univ _,0,val x 0⟩
      · rintro ⟨x,_,y,rfl⟩; exact ⟨x,(val x y).symm⟩
    rw [eq]
    let whole : Chart k 12 := ⟨[],[]⟩
    have cx : complexity (Set.univ : Set (Vec k 12)) 13 :=
      ⟨by decide,[whole],by simp,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩
    refine ⟨images k _ _ cx (fun i ↦ ?_),Or.inr ⟨by decide,
      (parametrizedImage_dimension (a:=0) Set.univ Q).trans (by simp [affineDim_univ])⟩⟩
    unfold totalDegree
    exact (Finset.sup_mono (support_map_subset φ (P j i))).trans
      (Finset.le_sup (f:=fun t : Bool × Fin 20 ↦ (P t.1 t.2).totalDegree) (Finset.mem_univ (j,i)))
  exact ⟨complexity_union_add (bounds true).1 (bounds false).1,codimAtLeast_union (bounds true).2 (bounds false).2⟩

private theorem extend_chart (φ : k →+* E) (c d : k) (moving : Bool) (a : Vec k 12) :
    extendVec φ (flatChart c d moving a)∈flatSupport (φ c) (φ d) := by
  have mem : extendVec φ (flatChart c d moving a)∈Set.range (flatChart (φ c) (φ d) moving) :=
    ⟨φ ∘ a,(map_flatChart φ c d moving a).symm⟩
  cases moving
  · exact Or.inr mem
  · exact Or.inl mem

theorem moving_flat_extend (φ : k →+* E) (c d : k) (p : Vec k 4) (V U : k) (f : Vec k 6)
    (m : Vec k 4) (t : k) (hy : p 1=0) (hw : p 3=t*p 0) (hu : U=V*t)
    (hm : m 2=c*V*t^2) (hf : f 0+c*p 2*t^2+d*t^3*p 0+f 3*t=0) :
    extendVec φ (Fin.append (Fin.append p (plane V U)) (Fin.append f m))∈flatSupport (φ c) (φ d) := by
  let a : Vec k 12 := ![p 0,p 2,t,V,f 1,f 2,f 3,f 4,f 5,m 0,m 1,m 3]
  have hc : -(c*p 2*t^2+d*t^3*p 0+f 3*t)=f 0 := by linear_combination -hf
  have eq : flatChart c d true a=Fin.append (Fin.append p (plane V U)) (Fin.append f m) := by
    unfold flatChart joined
    apply congrArg₂ Fin.append <;> apply congrArg₂ Fin.append <;>
      funext i <;> fin_cases i <;> simp [a,plane,hy,hw,hu,hm,hc]
  exact eq ▸ extend_chart φ c d true a

theorem stationary_flat_extend (φ : k →+* E) (c d : k) (p : Vec k 4) (V U : k) (f : Vec k 6)
    (m : Vec k 4) (t : k) (hy : p 1=0) (hp : p 0=0) (hw : p 3=0) (hu : U=V*t)
    (hm : m 2=c*V*t^2) :
    extendVec φ (Fin.append (Fin.append p (plane V U)) (Fin.append f m))∈flatSupport (φ c) (φ d) := by
  let a : Vec k 12 := ![f 0,p 2,t,V,f 1,f 2,f 3,f 4,f 5,m 0,m 1,m 3]
  have eq : flatChart c d false a=Fin.append (Fin.append p (plane V U)) (Fin.append f m) := by
    unfold flatChart joined
    apply congrArg₂ Fin.append <;> apply congrArg₂ Fin.append <;>
      funext i <;> fin_cases i <;> simp [a,plane,hp,hy,hw,hu,hm]
  exact eq ▸ extend_chart φ c d false a

end DimensionGrowth.SixOutputDoubleAxis
