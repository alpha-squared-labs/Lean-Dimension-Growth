/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRegularCentre
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
import all DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageGrid
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! A polynomial twist in the original nine variables, with both original
endpoints and the regular barycentre. Homogeneity of the normal open
allows clearing the sum of the two scalars in the third test. -/
public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.RegularRadical
variable {K k : Type} [Field K] [Field k]

private def xVar (K : Type) [Field K] (i : Fin 9) : Poly K (11+9) := X (i.natAdd 11)
private def hVar (K : Type) [Field K] (i : Fin 9) : Poly K (11+9) := X ((i.natAdd 2).castAdd 9)
private def aVar (K : Type) [Field K] (i : Fin 2) : Poly K (11+9) := X ((i.castAdd 9).castAdd 9)
private def xhVar (K : Type) [Field K] (i : Fin 9) := xVar K i+hVar K i

private def physicalPhase (F : Poly k 9) : Poly k 20 :=
  aVar k 0*aeval (xVar k) F + aVar k 1*aeval (xhVar k) F

private def physicalDomain (O : Set (Vec K 2)) (z : Vec K (2+9)) : Set (Vec K 9) :=
  let s := front (n:=9) z
  let h := back (m:=2) (n:=9) z
  {x | back (m:=7) x∈O ∧ back (m:=7) (x+h)∈O ∧ back (m:=7) ((s 0+s 1) • x+s 1 • h)∈O}

def physicalTwists (F : Poly k 9) (O : Set (Vec (Alg k) 2)) : Twists k 11 9 9 :=
  ⟨physicalDomain O,physicalPhase F,xVar k,1⟩

private theorem physicalDomain_complexity (b : ℕ) :
    ∃ B,∀ (K : Type) [Field K] (O : Set (Vec K 2)),complexity O b → complexity (joint (physicalDomain O)) B := by
  let d := 20+b+b*2
  refine ⟨d+(d+d+d*d)+d*(d+d+d*d),?_⟩
  intro K _ O cx
  let J (i : Fin 2) := xVar K (i.natAdd 7)
  let L (i : Fin 2) := xhVar K (i.natAdd 7)
  let M (i : Fin 2) := (aVar K 0+aVar K 1)*xVar K (i.natAdd 7)+aVar K 1*hVar K (i.natAdd 7)
  have dj (i) : (J i).totalDegree≤2 := by simp [J,xVar]
  have dl (i) : (L i).totalDegree≤2 := (totalDegree_add ..).trans (by simp [xVar,hVar])
  have dm (i) : (M i).totalDegree≤2 := by
    apply (totalDegree_add ..).trans (max_le _ _)
    · apply (totalDegree_mul ..).trans
      exact Nat.add_le_add ((totalDegree_add (aVar K 0) (aVar K 1)).trans (by simp [aVar]) : _≤1)
        (by simp [xVar] : (xVar K (i.natAdd 7)).totalDegree≤1)
    · apply (totalDegree_mul ..).trans
      simp [aVar,hVar]
  have read : joint (physicalDomain O)=(topTwistChartMap J ⁻¹' O) ∩
      ((topTwistChartMap L ⁻¹' O) ∩ (topTwistChartMap M ⁻¹' O)) := by
    ext y
    let x := back (m:=11) (n:=9) y
    let z := front (m:=11) (n:=9) y
    let h := back (m:=2) (n:=9) z
    let s := front (m:=2) (n:=9) z
    have jv : topTwistChartMap J y=back (m:=7) x := by
      funext i;exact eval_X ..
    have lv : topTwistChartMap L y=back (m:=7) (x+h) := by
      funext i;change eval y (_+_)=_;simp only [map_add,xVar,hVar,eval_X];rfl
    have mv : topTwistChartMap M y=back (m:=7) ((s 0+s 1) • x+s 1 • h) := by
      funext i;change eval y ((_+_)*_+_*_)=_;simp only [map_add,map_mul,aVar,xVar,hVar,eval_X];rfl
    change (_ ∧ _ ∧ _) ↔ topTwistChartMap J y∈O ∧ topTwistChartMap L y∈O ∧ topTwistChartMap M y∈O
    rw [jv,lv,mv];rfl
  rw [read]
  exact (topTwistChart_preimageComplexity J dj cx).inter
    ((topTwistChart_preimageComplexity L dl cx).inter (topTwistChart_preimageComplexity M dm cx))

theorem physicalTwists_size (b : ℕ) : ∃ B,∀ (k : Type) [Field k] (F : Poly k 9)
    (H : Submodule (Alg k) (Vec (Alg k) 2)) (O : Set (Vec (Alg k) 2)),
    F.IsHomogeneous 3 → admissibleOpen H O b → (physicalTwists F O).size B := by
  obtain ⟨d,domains⟩ := physicalDomain_complexity b
  obtain ⟨B,sized⟩ := polynomialTwists_size 11 9 9 d 4
  refine ⟨B,?_⟩
  intro k _ F H O hom adm
  obtain ⟨cx,subspaces,_,_,_,_,stable⟩ := adm
  refine sized k (physicalTwists F O) rfl (domains _ O cx) ?_ (fun i ↦ by simp [physicalTwists,xVar]) ?_
  · change (physicalPhase F).totalDegree≤4
    have xd (i : Fin 9) : (xVar k i).totalDegree≤1 := by simp [xVar]
    have hd (i : Fin 9) : (xhVar k i).totalDegree≤1 := (totalDegree_add ..).trans (by simp [xVar,hVar])
    have each (i : Fin 2) (G : Fin 9 → Poly k 20) (degree : ∀ j,(G j).totalDegree≤1) :
        (aVar k i*aeval G F).totalDegree≤4 := by
      apply (totalDegree_mul ..).trans
      exact Nat.add_le_add (by simp [aVar] : (aVar k i).totalDegree≤1)
        ((totalDegree_aeval_le (D:=1) F (fun j _ ↦ degree j)).trans (by simpa using hom.totalDegree_le))
    exact (totalDegree_add ..).trans (max_le (each 0 _ xd) (each 1 _ hd))
  · intro σ z x
    let s := front (n:=9) z
    let h := back (m:=2) (n:=9) z
    have plus : extendVec σ.toRingHom (back (m:=7) (n:=2) (x+h))=
        back (m:=7) (extendVec σ.toRingHom x+back (m:=2) (n:=9) (extendVec σ.toRingHom z)) := by
      ext i; exact map_add σ _ _
    have centre : extendVec σ.toRingHom (back (m:=7) (n:=2) ((s 0+s 1) • x+s 1 • h))=
        back (m:=7) ((σ (s 0)+σ (s 1)) • extendVec σ.toRingHom x+σ (s 1) • back (m:=2) (n:=9) (extendVec σ.toRingHom z)) := by
      ext i
      change σ ((_+_)*_+_*_)=(_+_)*_+_*_
      rw [map_add,map_mul,map_mul,map_add];rfl
    change (extendVec σ.toRingHom (back (m:=7) x)∈O ∧ _ ∧ _) ↔ _
    have head (i) : front (n:=9) (extendVec σ.toRingHom z) i=σ (s i) := rfl
    simp only [head]
    rw [←plus,←centre,stable,stable,stable]
    rfl

theorem physicalTwists_finiteFibres (F : Poly k 9) (O : Set (Vec (Alg k) 2)) :
    (physicalTwists F O).finiteFibres := by
  intro z y
  apply (Set.finite_singleton y).subset
  rintro x ⟨_,hx⟩
  have out : (physicalTwists F O).D z x=x := by
    ext i
    simp [Twists.D,physicalTwists,xVar,geometric,-Fin.natAdd_eq_addNat]
  exact out ▸ hx

private theorem physicalPhase_eval (F : Poly k 9) (s : Vec k 2) (h x : Vec k 9) :
    eval (Fin.append (Fin.append s h) x) (physicalPhase F)=s 0*eval x F+s 1*eval (x+h) F := by
  let y := Fin.append (Fin.append s h) x
  have read (G : Fin 9 → Poly k 20) : eval y (aeval G F)=eval (fun i ↦ eval y (G i)) F := by
    change aeval (R:=k) y (aeval G F)=_
    rw [comp_aeval_apply,aeval_eq_eval];rfl
  change eval y _=_
  simp [physicalPhase,read,y,aVar,xVar,xhVar,hVar,-Fin.natAdd_eq_addNat]
  rfl

/-- The three geometric tests specialize to both original endpoint tests
and the actual barycentre for every nonopposite pair of scalars. -/
theorem physicalTwists_trace [Fintype k] (F : Poly k 9) (P : Pencil k 7)
    {b : ℕ} {H : Submodule (Alg k) (Vec (Alg k) 2)} {O : Set (Vec (Alg k) 2)} (adm : admissibleOpen H O b)
    (grid : ∀ t : Vec k 2,geomGrid O t ↔ regularDirection P t)
    (ψ : AddChar k ℂ) (s : Vec k 2) (h w : Vec k 9) (den : s 0+s 1≠0) :
    extensionSum (physicalTwists F O).family (Algebra.ofId k (Alg k)) ψ (Fin.append (Fin.append s h) w)=
      phaseSum ψ {x | appendMask P.regularRadicalMask h x ∧ regularDirection P (back (m:=7) (x+(s 1/(s 0+s 1)) • h))}
        (fun x ↦ s 0*eval x F+s 1*eval (x+h) F+dot w x) := by
  obtain ⟨_,V,_,_,_,opens,_⟩ := adm
  let η := algebraMap k (Alg k)
  let c := s 0+s 1
  have cone (t : Vec k 2) : geomGrid O (c • t) ↔ geomGrid O t := by
    have sc : extendVec η (c • t)=η c • extendVec η t := by ext;exact map_mul η _ _
    have nz : η c≠0 := (map_ne_zero η).mpr den
    change extendVec η (c • t)∈O ↔ extendVec η t∈O
    rw [sc,opens];simp only [Set.mem_ofPred_eq,Submodule.smul_mem_iff _ nz]
  have domain (x : Vec k 9) : geomGrid ((physicalTwists F O).domain (extendVec η (Fin.append s h))) x ↔
      appendMask P.regularRadicalMask h x ∧ regularDirection P (back (m:=7) (x+(s 1/c) • h)) := by
    let t := back (m:=7) (n:=2) x
    let p := back (m:=7) (n:=2) h
    have head (i) : front (n:=9) (extendVec η (Fin.append s h)) i=η (s i) := congrArg η (Fin.append_left ..)
    have tail (i) : back (m:=2) (extendVec η (Fin.append s h)) i=η (h i) := congrArg η (Fin.append_right ..)
    have plus : back (m:=7) (n:=2) (extendVec η x+back (m:=2) (extendVec η (Fin.append s h)))=
        extendVec η (t+p) := by
      funext i
      change η (t i)+back (m:=2) (extendVec η (Fin.append s h)) (i.natAdd 7)=η (t i+p i)
      rw [tail,map_add];rfl
    have centre : back (m:=7) (n:=2) ((η (s 0)+η (s 1)) • extendVec η x+η (s 1) • back (m:=2) (extendVec η (Fin.append s h)))=
        extendVec η (c • (t+(s 1/c) • p)) := by
      ext i
      change (η (s 0)+η (s 1))*η (t i)+η (s 1)*back (m:=2) (extendVec η (Fin.append s h)) (i.natAdd 7)=η (c*(t i+(s 1/c)*p i))
      rw [tail,←map_add,←map_mul,←map_mul,←map_add]
      apply congrArg η
      change c*t i+s 1*p i=c*(t i+(s 1/c)*p i)
      field_simp [show c≠0 from den]
    change (_∈O ∧ _∈O ∧ _∈O) ↔ _
    rw [head,head]
    rw [plus,centre]
    change (geomGrid O t ∧ geomGrid O (t+p) ∧ geomGrid O (c • (t+(s 1/c) • p))) ↔ _
    rw [cone,grid,grid,grid,←regularDirection_mask]
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
    tauto
  rw [polynomialTwists_trace _ rfl]
  unfold phaseSum
  apply Finset.sum_congr rfl
  intro x _
  rw [Set.mem_ofPred_eq,domain]
  have out : (fun i ↦ eval (Fin.append (Fin.append s h) x) ((physicalTwists F O).outputs i))=x := by
    ext i;simp [physicalTwists,xVar,-Fin.natAdd_eq_addNat]
  simp only [Set.mem_ofPred_eq]
  rw [out]
  change (if _ then ψ (eval _ (physicalPhase F)+_) else 0)=_
  rw [physicalPhase_eval]

end DimensionGrowth.RegularRadical
