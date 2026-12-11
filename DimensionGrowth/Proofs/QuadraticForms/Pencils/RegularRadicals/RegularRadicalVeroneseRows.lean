/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalVeroneseSum
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TangentCurveSections
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen

/-! The exceptional Veronese frequencies lie on a proper quadric of the
original nine shift and nine frequency variables. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.RegularRadical

private theorem frequencySupport {k : Type} [Field k] {P : Pencil k 7} (V : VeroneseFrame P) :
    ∃ S : Set (Vec (Alg k) 18),complexity S 21 ∧ codimAtLeast S 1 ∧
      ∀ z : Vec k 18,geomGrid S z ↔ disc (V.frequency (front (m:=7) (n:=2) (back (m:=9) (n:=9) z)))=0 := by
  let j (i : Fin 7) := (i.castAdd 2).natAdd 9
  let L (i : Fin 3) : Poly k 18 := rename j (linForm (V.axes i))
  let D := L 0*L 2-L 1^2
  have norm (z : Vec k 18) (i : Fin 3) :
      eval z (L i)=V.frequency (front (m:=7) (n:=2) (back (m:=9) (n:=9) z)) i := by
    simp [L,linForm,VeroneseFrame.frequency,dot,front,back,j,mul_comm]
  have read (z : Vec k 18) : eval z D=disc (V.frequency (front (m:=7) (n:=2) (back (m:=9) (n:=9) z))) := by
    simp only [D,map_sub,map_mul,map_pow,norm,disc]
  let e₀ : Vec k 2 := ![1,0]
  let e₁ : Vec k 2 := ![0,1]
  let v : Vec k 7 := (fun i ↦ eval e₀ (P.b i))+(fun i ↦ eval e₁ (P.b i))
  have evalV (i : Fin 3) : V.frequency v i=veronese e₀ i+veronese e₁ i := by
    change (((fun i ↦ eval e₀ (P.b i))+(fun i ↦ eval e₁ (P.b i))) ⬝ᵥ (V.axes i))=_
    rw [add_dotProduct,←V.values,←V.values,output_eval,output_eval]
    rfl
  have proper : D≠0 := by
    let z : Vec k 18 := Fin.append (0:Vec k 9) (Fin.append v (0:Vec k 2))
    have tail : back (m:=9) (n:=9) z=Fin.append v (0:Vec k 2) := funext fun _ ↦ Fin.append_right ..
    have hd : front (m:=7) (n:=2) (Fin.append v (0:Vec k 2))=v := funext fun _ ↦ Fin.append_left ..
    intro zero
    have eq := read z
    rw [zero,map_zero,tail,hd] at eq
    simp [disc,evalV,veronese,e₀,e₁] at eq
  have deg (i : Fin 3) : (L i).IsHomogeneous 1 :=
    (IsHomogeneous.sum _ _ 1 (fun a _ ↦ isHomogeneous_C_mul_X ((V.axes i).val a) a)).rename_isHomogeneous
  have dd : D.IsHomogeneous 2 := (deg 0).mul (deg 2) |>.sub (by simpa using (deg 1).pow 2)
  let ι := algebraMap k (Alg k)
  have nd : geometric D≠0 := (map_ne_zero_iff _ (MvPolynomial.map_injective ι ι.injective)).mpr proper
  let S := {z | eval z (geometric D)=0}
  let C : Chart (Alg k) 18 := ⟨[geometric D],[]⟩
  have carrier : C.carrier=S := by ext z; simp [C,S,Chart.carrier]
  have degree : (geometric D).totalDegree≤2 := ((dd.map ι).totalDegree_le).trans (by decide)
  have bd : C.bounded 2 := by simpa [C,Chart.bounded] using degree
  refine ⟨S,?_,Or.inr ⟨by decide,affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d:=17) nd)⟩,?_⟩
  · rw [←carrier]
    exact (Chart.complexity_carrier bd).enlarge (by decide)
  intro z
  change eval (extendVec ι z) (geometric D)=0 ↔ _
  rw [show eval (extendVec ι z) (geometric D)=ι (eval z D) from (MvPolynomial.map_eval ι z D).symm,
    map_eq_zero_iff _ ι.injective,read]

/-- The regular m=4, f=3 row is (5,1) on the frequency cone and
(4,0) off it. Both bounds use the original scalar normalization. -/
theorem veroneseRegular_fitsFifth {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    {P : Pencil k 7} {F : Poly k 9} (hom : F.IsHomogeneous 3) (full : effective F=9)
    (three : finrank k P.commonRadical=3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) :
    fitsFifth (n:=9) (fun z : Vec k 18 ↦ if front (m:=9) (n:=9) z=0 then 0 else regularPart ψ F P (front (m:=9) (n:=9) z) (back (m:=9) (n:=9) z)) 4 98 := by
  obtain ⟨V⟩ := veroneseFrame P hom full three model
  obtain ⟨S,complex,codim,detect⟩ := frequencySupport V
  let T : Fin 2 → Set (Vec (Alg k) 18) := ![Set.univ,S]
  let rows : Fin 2 → ℝ×ℕ := ![(4,0),(5,1)]
  let G := fun z : Vec k 18 ↦ if front (m:=9) (n:=9) z=0 then 0 else regularPart ψ F P (front (m:=9) (n:=9) z) (back (m:=9) (n:=9) z)
  have q : 0≤residueSize k := Nat.cast_nonneg _
  apply fitsFifth_of_finiteSupports (n:=9) (b:=21) rows T G 4
  · intro i; fin_cases i <;> norm_num [rows]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · let W : Chart (Alg k) 18 := ⟨[],[]⟩
      exact ⟨by decide,[W],by simp,by simp [W,Chart.bounded],by simp [W,T,Chart.carrier]⟩
    · exact complex
  · intro i; fin_cases i
    · exact Or.inr ⟨by decide,by simp [T,rows,affineDim_univ]⟩
    · exact codim
  intro z
  by_cases h : front (m:=9) (n:=9) z=0
  · exact ⟨0,Set.mem_univ _,by simp [G,h,rows]; positivity⟩
  by_cases inside : geomGrid S z
  · refine ⟨1,inside,?_⟩
    have bd := (regularPart_bounds ψ nt odd hom full P model (m:=4) (by omega) (front (m:=9) (n:=9) z) (back (m:=9) (n:=9) z)).2 (by omega)
    norm_num [G,h,rows] at bd ⊢
    exact bd
  · refine ⟨0,Set.mem_univ _,?_⟩
    have off := V.off_bound hom full three model ψ nt odd (front (m:=9) (n:=9) z) (back (m:=9) (n:=9) z) (fun e ↦ inside ((detect z).mpr e))
    simpa [G,h,rows] using off

end DimensionGrowth.RegularRadical
