/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteUniversalTwists
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricTwistSupport
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointNonoppositeGeometry
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageGrid
import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
import all DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GeometricTwistParameters

/-! The two moving endpoint masks for the nonsplit geometric presentation
in the count with a base line and isolated points. The frame section and all quadratic coefficients vary
over the original field in one Fourier family. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.LinePoint
open QuaternaryFiniteTwists (Parameters)
variable {k : Type} [Field k] {n f : ℕ}

def frameRead {K : Type} [Field K] (a : Vec K (n*4)) (x : Vec K 4) : Vec K n :=
  fun i ↦ ∑ j,a (finProdFinEquiv (i,j))*x j

def maskParameters (E : Endpoint k n f 4) : Vec (Alg k) (n*4) :=
  let L := E.frame.symm.toLinearMap.comp (LinearMap.inr (Alg k) (Vec (Alg k) f) (Vec (Alg k) 4))
  let a : Fin n × Fin 4 ≃ Fin (n*4) := finProdFinEquiv
  fun i ↦ L.toMatrix' (a.symm i).1 (a.symm i).2

theorem frameParameters (E : Endpoint k n f 4) (x : Vec (Alg k) 4) :
    frameRead (maskParameters E) x=E.frame.symm (0,x) := by
  let L := E.frame.symm.toLinearMap.comp (LinearMap.inr (Alg k) (Vec (Alg k) f) (Vec (Alg k) 4))
  rw [show E.frame.symm (0,x)=L x from rfl,←L.toMatrix'_mulVec x]
  funext i
  let a : Fin n × Fin 4 ≃ Fin (n*4) := finProdFinEquiv
  change (∑ j,L.toMatrix' (a.symm (a (i,j))).1 (a.symm (a (i,j))).2*x j)=_
  simp only [Equiv.symm_apply_apply,mulVec,dotProduct]

def point {K : Type} [Field K] (s : Bool) (y : Vec K (n*4+Parameters f)) (x : Vec K 6) :=
  frameRead (n:=n) (front (n:=Parameters f) y)
    (front (m:=4) (n:=2) x+if s then front (n:=f) (back (m:=f*16) (back (m:=n*4) y)) else 0)

private def pointPoly (K : Type) [Field K] (n f : ℕ) (s : Bool) (i : Fin n) : Poly K ((n*4+Parameters f)+6) :=
  ∑ j : Fin 4,X (((finProdFinEquiv (i,j)).castAdd (Parameters f)).castAdd 6) *
    (X ((j.castAdd 2).natAdd (n*4+Parameters f))+
      if s then X ((((j.castAdd f).natAdd (f*16)).natAdd (n*4)).castAdd 6) else 0)

private theorem pointDegree (K : Type) [Field K] (n f : ℕ) (s : Bool) (i : Fin n) :
    (pointPoly K n f s i).totalDegree≤2 := by
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul ..).trans
  rw [totalDegree_X]
  change 1+_≤1+1
  apply Nat.add_le_add_left
  apply (totalDegree_add ..).trans (max_le (totalDegree_X _).le ?_)
  cases s <;> simp

private theorem pointEval {K : Type} [Field K] (s : Bool) (y : Vec K ((n*4+Parameters f)+6)) :
    topTwistChartMap (pointPoly K n f s) y=point s (front y) (back y) := by
  funext i
  cases s <;> simp [topTwistChartMap,pointPoly,point,frameRead,front,back]

def maskedFamily (k : Type) [Field k] (n f : ℕ) (O : Set (Vec (Alg k) n)) :
    Twists k (n*4+Parameters f) 6 (f+4) where
  domain y := {x∈(QuaternaryFiniteTwists.family k f).domain (back y) | point false y x∈O ∧ point true y x∈O}
  phase := 0
  outputs i := rename (Twists.dropCoefficients (n*4) (Parameters f) 6) ((QuaternaryFiniteTwists.family k f).outputs i)

private theorem maskedOutput (O : Set (Vec (Alg k) n)) (a : Vec (Alg k) (n*4))
    (y : Vec (Alg k) (Parameters f)) (x : Vec (Alg k) 6) :
    (maskedFamily k n f O).D (Fin.append a y) x=(QuaternaryFiniteTwists.family k f).D y x := by
  funext i
  simp only [Twists.D,maskedFamily,geometric,map_rename,eval_rename,Twists.dropCoefficients_read]

theorem maskedFinite (k : Type) [Field k] (n f : ℕ) (O : Set (Vec (Alg k) n)) : (maskedFamily k n f O).finiteFibres := by
  intro z w
  obtain ⟨⟨a,y⟩,rfl⟩ := (Fin.appendEquiv (α:=Alg k) (n*4) (Parameters f)).surjective z
  apply (QuaternaryFiniteTwists.finiteFibres k f y w).subset
  rintro x ⟨h,e⟩
  have tail : back (m:=n*4) (Fin.append a y)=y := funext (Fin.append_right a y)
  exact ⟨tail ▸ h.1,(maskedOutput O a y x).symm.trans e⟩

theorem maskedSize (n f a : ℕ) : ∃ b,∀ (k : Type) [Field k] (E : Endpoint k n f 4),
    complexity E.openSet a → (maskedFamily k n f E.openSet).size b := by
  obtain ⟨u,data⟩ := QuaternaryFiniteTwists.family_size f
  let t := Parameters f
  let N := n*4+t
  let c := (N+6)+a+a*2
  let m := c+c+c*c
  let d := (N+6)+((t+6)+u)
  obtain ⟨b,size⟩ := polynomialTwists_size N 6 (f+4) (d+m+d*m) u
  refine ⟨b,?_⟩
  intro k _ E cx
  let K := Alg k
  let T := QuaternaryFiniteTwists.family k f
  let J := LinearMap.funLeft K K (Twists.dropCoefficients (n*4) t 6)
  let L : Vec K (t+6) →ₗ[K] Vec K ((t+(f+4))+6) := LinearMap.pi
    (Fin.addCases (Fin.addCases (fun i ↦ LinearMap.proj (i.castAdd 6)) (fun _ ↦ 0)) (fun i ↦ LinearMap.proj (i.natAdd t)))
  have orig : joint T.domain=L ⁻¹' joint T.family.domain := by
    ext y
    change back y∈T.domain (front y) ↔ back (L y)∈T.domain (front (n:=f+4) (front (n:=6) (L y)))
    have tail : back (m:=t+(f+4)) (L y)=back (m:=t) y := by funext i;simp [L,back,-Fin.natAdd_eq_addNat]
    have head : front (n:=f+4) (front (n:=6) (L y))=front (n:=6) y := by funext i;simp [L,front]
    rw [tail,head]
  have take (y : Vec K (N+6)) : J y=Fin.append (back (m:=n*4) (front (n:=6) y)) (back (m:=N) y) := by
    funext i;cases i using Fin.addCases <;> simp [J,N,Twists.dropCoefficients,front,back,-Fin.natAdd_eq_addNat]
  have masks (s : Bool) : complexity ((topTwistChartMap (pointPoly K n f s)) ⁻¹' E.openSet) c :=
    topTwistChart_preimageComplexity _ (pointDegree K n f s) cx
  have mask : joint (maskedFamily k n f E.openSet).domain=J ⁻¹' joint T.domain ∩
      (topTwistChartMap (pointPoly K n f false) ⁻¹' E.openSet ∩ topTwistChartMap (pointPoly K n f true) ⁻¹' E.openSet) := by
    ext y
    change _ ↔ (J y∈joint T.domain ∧ _ ∧ _)
    have h : J y∈joint T.domain ↔ back (m:=N) y∈T.domain (back (m:=n*4) (front (n:=6) y)) := by
      rw [take]
      let x := back (m:=N) y
      let u := back (m:=n*4) (front (n:=6) y)
      change back (Fin.append u x)∈T.domain (front (Fin.append u x)) ↔ _
      rw [show back (Fin.append u x)=x from funext (Fin.append_right u x),show front (Fin.append u x)=u from funext (Fin.append_left u x)]
    simp only [Set.mem_preimage,pointEval,h]
    rfl
  apply size k _ rfl
  · rw [mask,orig]
    exact (complexity_linearPullback J (complexity_linearPullback L (data k).2.2.2.1.1)).inter ((masks false).inter (masks true))
  · simp [maskedFamily]
  · exact fun i ↦ (totalDegree_rename_le ..).trans ((data k).2.1 i)
  intro σ y x
  let g := σ.toRingHom
  let v := back (m:=n*4) y
  have head : front (n:=f+4) (Fin.append v (0:Vec K (f+4)))=v := funext (Fin.append_left _ _)
  have mapped : front (n:=f+4) (extendVec g (Fin.append v (0:Vec K (f+4))))=extendVec g v :=
    funext fun i ↦ congrArg σ (Fin.append_left ..)
  have stable := ((data k).2.2.2.2 σ (Fin.append v (0:Vec K (f+4))) x).1
  change extendVec g x∈T.domain (front (n:=f+4) (extendVec g (Fin.append v (0:Vec K (f+4))))) ↔
    x∈T.domain (front (n:=f+4) (Fin.append v (0:Vec K (f+4)))) at stable
  rw [mapped,head] at stable
  have chk (s : Bool) : point (n:=n) (f:=f) s (extendVec g y) (extendVec g x)∈E.openSet ↔ point s y x∈E.openSet := by
    have eq : point (n:=n) (f:=f) s (extendVec g y) (extendVec g x)=extendVec g (point s y x) := by
      funext i;cases s <;> simp [point,frameRead,front,back,extendVec,map_sum]
    rw [eq];exact E.descent σ _
  exact and_congr stable (and_congr (chk false) (chk true))

theorem frozenMask (M : NormalForms (Alg k) 4 f) (E : Endpoint k n f 4) (c : Vec (Alg k) (f*16))
    (read : ∀ x,QuaternaryFiniteTwists.quadraticRead c x=M.mapValue x) (z : Vec (Alg k) (4+f)) :
    let Z := Fin.append (maskParameters E) (Fin.append c z)
    (maskedFamily k n f E.openSet).domain Z=retained E.normalOpen (front z) (twoEndpointFiber M (front z) (back z)) ∧
      ∀ x,(maskedFamily k n f E.openSet).D Z x=pairCoefficients M (front (n:=f) z) x := by
  intro Z
  have a : front (n:=Parameters f) Z=maskParameters E := funext (Fin.append_left _ _)
  have y : back (m:=n*4) Z=Fin.append c z := funext (Fin.append_right _ _)
  have tail : back (m:=f*16) (Fin.append c z)=z := funext (Fin.append_right _ _)
  have mask (s : Bool) (x : Vec (Alg k) 6) : point s Z x∈E.openSet ↔
      front (m:=4) (n:=2) x+(if s then front (n:=f) z else 0)∈E.normalOpen := by
    rw [point,a,y,tail,frameParameters,E.open_eq,E.frame.apply_symm_apply]
  obtain ⟨d,out⟩ := QuaternaryFiniteTwists.frozen M c read z
  constructor
  · ext x
    change (_∈(QuaternaryFiniteTwists.family k f).domain (back Z) ∧ _ ∧ _) ↔ _
    simp only [y,d,mask,Bool.false_eq_true,ite_false,ite_true,add_zero,retained,Set.mem_ofPred_eq]
  intro x
  exact (maskedOutput E.openSet _ _ x).trans (out x)

end DimensionGrowth.LinePoint
