/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureAxisMoving
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! The totally flat phases lie in three polynomial images of affine
12-space in the twenty joined shift-frequency coordinates. -/
@[expose] public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth.SixOutputPureAxis
open SixOutputMixedFrame
variable {k : Type} [Field k]

def joined {R : Type} [Zero R] (p : Vec R 4) (V U : R) (d : Vec R 6) (l : Vec R 4) : Vec R 20 :=
  Fin.append (Fin.append p (![V,0,0,U,0,0] : Vec R 6)) (Fin.append d l)

def flatMap {R : Type} [CommRing R] (j : Fin 3) (a : Vec R 12) : Vec R 20 :=
  if j=0 then
    joined ![a 0,0,a 1,a 0*a 2] (a 0*a 3) (a 0*a 4) ![-a 5*a 2,a 6,a 7,a 5,a 8,a 9]
      ![-a 11*a 2+a 5*(a 3*a 2-a 4),a 10,0,a 11]
  else
    joined ![0,0,a 0,if j=1 then 0 else a 6] (a 1) (a 2)
      ![a 3,a 4,a 5,if j=1 then a 6 else 0,a 7,a 8] ![a 9,a 10,0,a 11]

private theorem map_joined {R E : Type} [CommRing R] [CommRing E] (φ : R →+* E)
    (p : Vec R 4) (V U : R) (d : Vec R 6) (l : Vec R 4) :
    φ ∘ joined p V U d l=joined (φ ∘ p) (φ V) (φ U) (φ ∘ d) (φ ∘ l) := by
  funext i
  change Fin (10+10) at i
  cases i using Fin.addCases with
  | left i =>
    simp only [Function.comp_apply,joined,Fin.append_left]
    change Fin (4+6) at i
    cases i using Fin.addCases with
    | left i => simp only [Fin.append_left,Function.comp_apply]
    | right i => simp only [Fin.append_right]; fin_cases i <;> simp
  | right i =>
    simp only [Function.comp_apply,joined,Fin.append_right]
    change Fin (6+4) at i
    cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,Function.comp_apply]

private theorem chart_map {R E : Type} [CommRing R] [CommRing E] (φ : R →+* E)
    (j : Fin 3) (a : Vec R 12) : φ ∘ flatMap j a=flatMap j (φ ∘ a) := by
  fin_cases j <;> simp [flatMap,map_joined] <;> congr 1 <;> funext i <;> fin_cases i <;> simp

def chartSet (k : Type) [Field k] (j : Fin 3) := Set.range (flatMap (R:=k) j)

private theorem chart_bounds :
    ∃ b,∀ (k : Type) [Field k] [IsAlgClosed k] (j : Fin 3),
      complexity (chartSet k j) b ∧ codimAtLeast (chartSet k j) 8 := by
  let P (j : Fin 3) := flatMap j (X : Vec (Poly ℤ 12) 12)
  let deg := Finset.univ.sup (fun i : Fin 3 × Fin 20 ↦ (P i.1 i.2).totalDegree)
  obtain ⟨b,images⟩ := parametrizedImage_complexity 12 0 20 13 deg
  refine ⟨b,?_⟩
  intro k _ _ j
  let φ := Int.castRingHom k
  let Q (i : Fin 20) := map φ (P j i)
  have val (x : Vec k 12) (y : Vec k 0) : (fun i ↦ eval (Fin.append x y) (Q i))=flatMap j x := by
    have noFree : Fin.append x y=x := funext (Fin.append_left x y)
    simpa [noFree,Q,P,Function.comp_def] using chart_map ((eval (Fin.append x y)).comp (map φ)) j (X : Vec (Poly ℤ 12) 12)
  have eq : chartSet k j=parametrizedImage (a:=0) Set.univ Q := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩;exact ⟨x,Set.mem_univ _,0,val x 0⟩
    · rintro ⟨x,_,y,rfl⟩;exact ⟨x,(val x y).symm⟩
  rw [eq]
  let whole : Chart k 12 := ⟨[],[]⟩
  have cx : complexity (Set.univ : Set (Vec k 12)) 13 :=
    ⟨by decide,[whole],by simp,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩
  refine ⟨images k _ _ cx (fun i ↦ ?_),Or.inr ⟨by decide,(parametrizedImage_dimension (a:=0) Set.univ Q).trans (by simp [affineDim_univ])⟩⟩
  unfold totalDegree
  exact (Finset.sup_mono (support_map_subset φ (P j i))).trans
    (Finset.le_sup (f:=fun t : Fin 3 × Fin 20 ↦ (P t.1 t.2).totalDegree) (Finset.mem_univ (j,i)))

def flatSupport (k : Type) [Field k] : Set (Vec k 20) := (chartSet k 0∪chartSet k 1)∪chartSet k 2

/-- The same complexity bound works in every algebraically closed field. -/
theorem flatSupport_bounds :
    ∃ b,∀ (k : Type) [Field k] [IsAlgClosed k],complexity (flatSupport k) b ∧ codimAtLeast (flatSupport k) 8 := by
  obtain ⟨b,bounds⟩ := chart_bounds
  exact ⟨b+b+b,fun k _ _ ↦ ⟨complexity_union_add (complexity_union_add (bounds k 0).1 (bounds k 1).1) (bounds k 2).1,
    codimAtLeast_union (codimAtLeast_union (bounds k 0).2 (bounds k 1).2) (bounds k 2).2⟩⟩

/-- On a moving endpoint the two flatness equations determine the displacement
C and the tangent frequency L once the other twelve coordinates are fixed. -/
theorem moving_flat_mem (p : Vec k 4) (V U : k) (d : Vec k 6) (l : Vec k 4)
    (hp : p 0≠0) (hy : p 1=0) (hz : l 2=0)
    (ha : quadraticFactor (p 0) (p 3) (d 0) (d 3)=0)
    (hb : linearFactor (p 0) (p 3) V U (d 0) (d 3) (l 0) (l 3)=0) :
    Fin.append (Fin.append p (plane V U)) (Fin.append d l)∈flatSupport k := by
  let a : Vec k 12 := ![p 0,p 2,p 3/p 0,V/p 0,U/p 0,d 3,d 1,d 2,d 4,d 5,l 1,l 3]
  refine Or.inl (Or.inl ⟨a,?_⟩)
  have hc : -(d 3)*(p 3/p 0)=d 0 := by
    dsimp [quadraticFactor] at ha
    linear_combination -ha
  have hl : -(l 3)*(p 3/p 0)+(d 3)*(V/p 0*(p 3/p 0)-U/p 0)=l 0 := by
    dsimp only [linearFactor] at hb
    rw [ha] at hb
    dsimp only [offset] at hb
    linear_combination -hb
  change joined _ _ _ _ _ = _
  unfold joined
  apply congrArg₂ Fin.append
  · apply congrArg₂ Fin.append <;> funext i <;> fin_cases i <;> simp [a,plane,hy,field]
  · apply congrArg₂ Fin.append <;> funext i <;> fin_cases i <;> simp [a,hc,hz]; simpa using hl

/-- On stationary endpoints the last flatness equation splits into the two
coordinate hyperplanes W=0 and D=0. -/
theorem stationary_flat_mem (p : Vec k 4) (V U : k) (d : Vec k 6) (l : Vec k 4)
    (hp : p 0=0) (hy : p 1=0) (hz : l 2=0) (dw : d 3*p 3=0) :
    Fin.append (Fin.append p (plane V U)) (Fin.append d l)∈flatSupport k := by
  rcases mul_eq_zero.mp dw with nd|nw
  · let a : Vec k 12 := ![p 2,V,U,d 0,d 1,d 2,p 3,d 4,d 5,l 0,l 1,l 3]
    refine Or.inr ⟨a,?_⟩
    change joined _ _ _ _ _ = _
    unfold joined
    apply congrArg₂ Fin.append
    · apply congrArg₂ Fin.append <;> funext i <;> fin_cases i <;> simp [a,plane,hp,hy]
    · apply congrArg₂ Fin.append <;> funext i <;> fin_cases i <;> simp [a,nd,hz]
  · let a : Vec k 12 := ![p 2,V,U,d 0,d 1,d 2,d 3,d 4,d 5,l 0,l 1,l 3]
    refine Or.inl (Or.inr ⟨a,?_⟩)
    change joined _ _ _ _ _ = _
    unfold joined
    apply congrArg₂ Fin.append
    · apply congrArg₂ Fin.append <;> funext i <;> fin_cases i <;> simp [a,plane,hp,hy,nw]
    · apply congrArg₂ Fin.append <;> funext i <;> fin_cases i <;> simp [a,hz]

private theorem extend_flat {E : Type} [Field E] (φ : k →+* E) (x : Vec k 20) (h : x∈flatSupport k) :
    extendVec φ x∈flatSupport E := by
  have chart (j) (h : x∈chartSet k j) : extendVec φ x∈chartSet E j := by
    obtain ⟨a,rfl⟩ := h
    exact ⟨φ ∘ a,(chart_map φ j a).symm⟩
  exact h.elim (fun h ↦ Or.inl (h.imp (chart 0) (chart 1))) (fun h ↦ Or.inr (chart 2 h))

/-- For the actual paired sum on the critical output plane, all frequencies
satisfy the q^7 bound and the half-power saving holds outside a fixed
codimension-eight set over the algebraic closure. -/
theorem critical_bounds [Fintype k] {n : ℕ} (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k 6 × Vec k 4))
    (form : ∀ a s,eval (e.symm (a,s)) F=dot a (values s)) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (h l : Vec k n) (V U : k) (py : (e h).2 1=0)
    (v : normalCovector e l=plane V U) :
    let G := scalarPiece ψ F {y | values (e y).2≠0} (fun _ y b r ↦ keep (e h).2 (e y).2 b r) h l
    let z := Fin.append (Fin.append (e h).2 (normalCovector e l)) (Fin.append (e h).1 (tangentCovector e l))
    ‖G‖≤residueSize k^7 ∧ (extendVec (algebraMap k (Alg k)) z∉flatSupport (Alg k) →
      ‖G‖≤residueSize k^6*(Real.sqrt (residueSize k)+5)) := by
  intro G z
  refine ⟨critical_trivial_bound F e form ψ nt h l V U py v,?_⟩
  intro outside
  have off : z∉flatSupport k := fun mem ↦ outside (extend_flat _ z mem)
  by_cases hz : tangentCovector e l 2=0
  swap
  · rw [show G=0 by dsimp only [G];rw [critical_trace F e form ψ nt h l V U py v,ite_eq_right hz],norm_zero]
    positivity
  by_cases hp : (e h).2 0=0
  · have nd : (e h).1 3*(e h).2 3≠0 := by
      intro dw;apply off;dsimp only [z];rw [v];exact stationary_flat_mem _ _ _ _ _ hp py hz dw
    exact (critical_stationary_bound F e form ψ nt odd h l V U hp py v nd).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · apply critical_moving_bound F e form ψ nt odd h l V U hp py v
    by_contra! flat
    apply off;dsimp only [z];rw [v]
    exact moving_flat_mem _ _ _ _ _ hp py hz flat.1 flat.2

end DimensionGrowth.SixOutputPureAxis
