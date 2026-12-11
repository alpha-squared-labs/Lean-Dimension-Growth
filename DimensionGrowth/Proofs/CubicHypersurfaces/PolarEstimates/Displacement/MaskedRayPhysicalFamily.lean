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
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayPartition

/-! Physical Fourier families with a homogeneous normal open for the
two endpoints and a separate homogeneous open for the barycentre. -/
public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.MaskedRay
variable {K k : Type} [Field K] [Field k] {N : ℕ}

private def xVar (K : Type) [Field K] (i : Fin (N+2)) : Poly K ((2+(N+2))+(N+2)) := X (i.natAdd (2+(N+2)))
private def hVar (K : Type) [Field K] (i : Fin (N+2)) : Poly K ((2+(N+2))+(N+2)) := X ((i.natAdd 2).castAdd (N+2))
private def aVar (K : Type) [Field K] (i : Fin 2) : Poly K ((2+(N+2))+(N+2)) := X ((i.castAdd (N+2)).castAdd (N+2))
private def xhVar (K : Type) [Field K] (i : Fin (N+2)) := xVar (N:=N) K i+hVar (N:=N) K i

private def physicalPhase (F : Poly k (N+2)) : Poly k ((2+(N+2))+(N+2)) :=
  aVar (N:=N) k 0*aeval (xVar (N:=N) k) F + aVar (N:=N) k 1*aeval (xhVar (N:=N) k) F

private def physicalDomain (O U : Set (Vec K 2)) (z : Vec K (2+(N+2))) : Set (Vec K (N+2)) :=
  let s := front (n:=(N+2)) z
  let h := back (m:=2) (n:=(N+2)) z
  {x | back (m:=N) x∈O ∧ back (m:=N) (x+h)∈O ∧ back (m:=N) ((s 0+s 1) • x+s 1 • h)∈U}

def physicalTwists (F : Poly k (N+2)) (O : Set (Vec (Alg k) 2)) : Twists k (2+(N+2)) (N+2) (N+2) :=
  ⟨physicalDomain (N:=N) O O,physicalPhase F,xVar (N:=N) k,1⟩

def physicalTwistsOn (F : Poly k (N+2)) (O U : Set (Vec (Alg k) 2)) : Twists k (2+(N+2)) (N+2) (N+2) :=
  { physicalTwists F O with domain := physicalDomain (N:=N) O U }

private theorem physicalDomain_complexity (N b : ℕ) :
    ∃ B,∀ (K : Type) [Field K] (O U : Set (Vec K 2)),complexity O b → complexity U b →
      complexity (joint (physicalDomain (N:=N) O U)) B := by
  let d := ((2+(N+2))+(N+2))+b+b*2
  refine ⟨d+(d+d+d*d)+d*(d+d+d*d),?_⟩
  intro K _ O U cx cu
  let J (i : Fin 2) := xVar (N:=N) K (i.natAdd N)
  let L (i : Fin 2) := xhVar (N:=N) K (i.natAdd N)
  let M (i : Fin 2) := (aVar (N:=N) K 0+aVar (N:=N) K 1)*xVar (N:=N) K (i.natAdd N)+aVar (N:=N) K 1*hVar (N:=N) K (i.natAdd N)
  have dj (i) : (J i).totalDegree≤2 := by simp [J,xVar]
  have dl (i) : (L i).totalDegree≤2 := (totalDegree_add ..).trans (by simp [xVar,hVar])
  have dm (i) : (M i).totalDegree≤2 := by
    apply (totalDegree_add ..).trans (max_le _ _)
    · apply (totalDegree_mul ..).trans
      exact Nat.add_le_add ((totalDegree_add (aVar (N:=N) K 0) (aVar (N:=N) K 1)).trans (by simp [aVar]) : _≤1)
        (by simp [xVar] : (xVar (N:=N) K (i.natAdd N)).totalDegree≤1)
    · apply (totalDegree_mul ..).trans
      simp [aVar,hVar]
  have read : joint (physicalDomain (N:=N) O U)=(topTwistChartMap J ⁻¹' O) ∩
      ((topTwistChartMap L ⁻¹' O) ∩ (topTwistChartMap M ⁻¹' U)) := by
    ext y
    let x := back (m:=(2+(N+2))) (n:=(N+2)) y
    let z := front (m:=(2+(N+2))) (n:=(N+2)) y
    let h := back (m:=2) (n:=(N+2)) z
    let s := front (m:=2) (n:=(N+2)) z
    have jv : topTwistChartMap J y=back (m:=N) x := by
      funext i;exact eval_X ..
    have lv : topTwistChartMap L y=back (m:=N) (x+h) := by
      funext i;change eval y (_+_)=_;simp only [map_add,xVar,hVar,eval_X];rfl
    have mv : topTwistChartMap M y=back (m:=N) ((s 0+s 1) • x+s 1 • h) := by
      funext i;change eval y ((_+_)*_+_*_)=_;simp only [map_add,map_mul,aVar,xVar,hVar,eval_X];rfl
    change (_ ∧ _ ∧ _) ↔ topTwistChartMap J y∈O ∧ topTwistChartMap L y∈O ∧ topTwistChartMap M y∈U
    rw [jv,lv,mv];rfl
  rw [read]
  exact (topTwistChart_preimageComplexity J dj cx).inter
    ((topTwistChart_preimageComplexity L dl cx).inter (topTwistChart_preimageComplexity M dm cu))

theorem physicalTwistsOn_size (N b : ℕ) : ∃ B,∀ (k : Type) [Field k] (F : Poly k (N+2))
    (H J : Submodule (Alg k) (Vec (Alg k) 2)) (O U : Set (Vec (Alg k) 2)),
    F.IsHomogeneous 3 → admissibleOpen H O b → admissibleOpen J U b → (physicalTwistsOn F O U).size B := by
  obtain ⟨d,domains⟩ := physicalDomain_complexity N b
  obtain ⟨B,sized⟩ := polynomialTwists_size (2+(N+2)) (N+2) (N+2) d 4
  refine ⟨B,?_⟩
  intro k _ F H J O U hom adm openU
  obtain ⟨cx,_,_,_,_,_,stable⟩ := adm
  obtain ⟨cu,_,_,_,_,_,stableU⟩ := openU
  refine sized k (physicalTwistsOn F O U) rfl (domains _ O U cx cu) ?_
    (fun i ↦ by simp [physicalTwistsOn,physicalTwists,xVar]) ?_
  · change (physicalPhase F).totalDegree≤4
    have xd (i : Fin (N+2)) : (xVar (N:=N) k i).totalDegree≤1 := by simp [xVar]
    have hd (i : Fin (N+2)) : (xhVar (N:=N) k i).totalDegree≤1 := (totalDegree_add ..).trans (by simp [xVar,hVar])
    have each (i : Fin 2) (G : Fin (N+2) → Poly k ((2+(N+2))+(N+2))) (degree : ∀ j,(G j).totalDegree≤1) :
        (aVar (N:=N) k i*aeval G F).totalDegree≤4 := by
      apply (totalDegree_mul ..).trans
      exact Nat.add_le_add (by simp [aVar] : (aVar (N:=N) k i).totalDegree≤1)
        ((totalDegree_aeval_le (D:=1) F (fun j _ ↦ degree j)).trans (by simpa using hom.totalDegree_le))
    exact (totalDegree_add ..).trans (max_le (each 0 _ xd) (each 1 _ hd))
  · intro σ z x
    let s := front (n:=(N+2)) z
    let h := back (m:=2) (n:=(N+2)) z
    have plus : extendVec σ.toRingHom (back (m:=N) (n:=2) (x+h))=
        back (m:=N) (extendVec σ.toRingHom x+back (m:=2) (n:=(N+2)) (extendVec σ.toRingHom z)) := by
      ext i; exact map_add σ _ _
    have centre : extendVec σ.toRingHom (back (m:=N) (n:=2) ((s 0+s 1) • x+s 1 • h))=
        back (m:=N) ((σ (s 0)+σ (s 1)) • extendVec σ.toRingHom x+σ (s 1) • back (m:=2) (n:=(N+2)) (extendVec σ.toRingHom z)) := by
      ext i
      change σ ((_+_)*_+_*_)=(_+_)*_+_*_
      rw [map_add,map_mul,map_mul,map_add];rfl
    change (extendVec σ.toRingHom (back (m:=N) x)∈O ∧ _ ∧ _) ↔ _
    have head (i) : front (n:=(N+2)) (extendVec σ.toRingHom z) i=σ (s i) := rfl
    simp only [head]
    rw [←plus,←centre,stable,stable,stableU]
    rfl

theorem physicalTwists_size (N b : ℕ) : ∃ B,∀ (k : Type) [Field k] (F : Poly k (N+2))
    (H : Submodule (Alg k) (Vec (Alg k) 2)) (O : Set (Vec (Alg k) 2)),
    F.IsHomogeneous 3 → admissibleOpen H O b → (physicalTwists F O).size B := by
  obtain ⟨B,size⟩ := physicalTwistsOn_size N b
  exact ⟨B,fun k _ F H O hom adm ↦ size k F H H O O hom adm adm⟩

theorem physicalTwistsOn_finiteFibres (F : Poly k (N+2)) (O U : Set (Vec (Alg k) 2)) :
    (physicalTwistsOn F O U).finiteFibres := by
  intro z y
  apply (Set.finite_singleton y).subset
  rintro x ⟨_,hx⟩
  have out : (physicalTwistsOn F O U).D z x=x := by
    ext i
    simp [Twists.D,physicalTwistsOn,physicalTwists,xVar,geometric,-Fin.natAdd_eq_addNat]
  exact out ▸ hx

theorem physicalTwists_finiteFibres (F : Poly k (N+2)) (O : Set (Vec (Alg k) 2)) :
    (physicalTwists F O).finiteFibres := physicalTwistsOn_finiteFibres F O O

private theorem physicalPhase_eval (F : Poly k (N+2)) (s : Vec k 2) (h x : Vec k (N+2)) :
    eval (Fin.append (Fin.append s h) x) (physicalPhase F)=s 0*eval x F+s 1*eval (x+h) F := by
  let y := Fin.append (Fin.append s h) x
  have read (G : Fin (N+2) → Poly k ((2+(N+2))+(N+2))) : eval y (aeval G F)=eval (fun i ↦ eval y (G i)) F := by
    change aeval (R:=k) y (aeval G F)=_
    rw [comp_aeval_apply,aeval_eq_eval];rfl
  change eval y _=_
  simp [physicalPhase,read,y,aVar,xVar,xhVar,hVar,-Fin.natAdd_eq_addNat]
  exact Or.inl rfl

theorem physicalTraceOn [Fintype k] (F : Poly k (N+2)) (M T : EndpointOpen k) (O U : Set (Vec (Alg k) 2))
    (grid : ∀ t : Vec k 2,geomGrid O t ↔ M.test t) (gridU : ∀ t : Vec k 2,geomGrid U t ↔ T.test t)
    (ψ : AddChar k ℂ) (s : Vec k 2) (h w : Vec k (N+2)) (den : s 0+s 1≠0) :
    extensionSum (physicalTwistsOn F O U).family (Algebra.ofId k (Alg k)) ψ (Fin.append (Fin.append s h) w)=
      phaseSum ψ {x | appendMask M.mask h x ∧ T.test (back (m:=N) (x+(s 1/(s 0+s 1)) • h))}
        (fun x ↦ s 0*eval x F+s 1*eval (x+h) F+dot w x) := by
  let η := algebraMap k (Alg k)
  let c := s 0+s 1
  have domain (x : Vec k (N+2)) : geomGrid ((physicalTwistsOn F O U).domain (extendVec η (Fin.append s h))) x ↔
      appendMask M.mask h x ∧ T.test (back (m:=N) (x+(s 1/c) • h)) := by
    let t := back (m:=N) (n:=2) x
    let p := back (m:=N) (n:=2) h
    have head (i) : front (n:=(N+2)) (extendVec η (Fin.append s h)) i=η (s i) := congrArg η (Fin.append_left ..)
    have tail (i) : back (m:=2) (extendVec η (Fin.append s h)) i=η (h i) := congrArg η (Fin.append_right ..)
    have plus : back (m:=N) (n:=2) (extendVec η x+back (m:=2) (extendVec η (Fin.append s h)))=
        extendVec η (t+p) := by
      funext i
      change η (t i)+back (m:=2) (extendVec η (Fin.append s h)) (i.natAdd N)=η (t i+p i)
      rw [tail,map_add];rfl
    have centre : back (m:=N) (n:=2) ((η (s 0)+η (s 1)) • extendVec η x+η (s 1) • back (m:=2) (extendVec η (Fin.append s h)))=
        extendVec η (c • (t+(s 1/c) • p)) := by
      ext i
      change (η (s 0)+η (s 1))*η (t i)+η (s 1)*back (m:=2) (extendVec η (Fin.append s h)) (i.natAdd N)=η (c*(t i+(s 1/c)*p i))
      rw [tail,←map_add,←map_mul,←map_mul,←map_add]
      apply congrArg η
      change c*t i+s 1*p i=c*(t i+(s 1/c)*p i)
      field_simp [show c≠0 from den]
    change (_∈O ∧ _∈O ∧ _∈U) ↔ _
    rw [head,head]
    rw [plus,centre]
    change (geomGrid O t ∧ geomGrid O (t+p) ∧ geomGrid U (c • (t+(s 1/c) • p))) ↔ _
    rw [grid,grid,gridU,T.smul _ den]
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
    tauto
  rw [polynomialTwists_trace _ rfl]
  unfold phaseSum
  apply Finset.sum_congr rfl
  intro x _
  rw [Set.mem_ofPred_eq,domain]
  have out : (fun i ↦ eval (Fin.append (Fin.append s h) x) ((physicalTwistsOn F O U).outputs i))=x := by
    ext i;simp [physicalTwistsOn,physicalTwists,xVar,-Fin.natAdd_eq_addNat]
  simp only [Set.mem_ofPred_eq]
  rw [out]
  change (if _ then ψ (eval _ (physicalPhase F)+_) else 0)=_
  rw [physicalPhase_eval]

theorem physicalTrace [Fintype k] (F : Poly k (N+2)) (M : EndpointOpen k) (O : Set (Vec (Alg k) 2))
    (grid : ∀ t : Vec k 2,geomGrid O t ↔ M.test t)
    (ψ : AddChar k ℂ) (s : Vec k 2) (h w : Vec k (N+2)) (den : s 0+s 1≠0) :
    extensionSum (physicalTwists F O).family (Algebra.ofId k (Alg k)) ψ (Fin.append (Fin.append s h) w)=
      phaseSum ψ {x | appendMask M.mask h x ∧ M.test (back (m:=N) (x+(s 1/(s 0+s 1)) • h))}
        (fun x ↦ s 0*eval x F+s 1*eval (x+h) F+dot w x) :=
  physicalTraceOn F M M O O grid grid ψ s h w den


end DimensionGrowth.MaskedRay
