/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioRankGraph
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarGraphCorrelation
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarKernelPairs

/-! A fixed presentation of the four-dimensional source of the ternary
ratio transform, with its sign on the last output. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.CubicRatio
open BettiPhaseGraph
variable {k : Type} [Field k]
local notation "K" => Alg k

def ratioGraph (P : Poly k 3) (U : k) (w : Vec K 4) : Set (Vec K 6) :=
  (Deligne.phaseCoordinateGraph (ratioPhase P U)).domain w

def denominator {F : Type} [Field F] : Poly F 6 := X 3*(1-X 3)

def offset {F : Type} [Field F] (w : Vec F 4) : Poly F 6 :=
  C (w 0)*X 0+C (w 1)*X 1+C (w 2)*X 2-C (w 3)*X 3

def numerator (P : Poly k 3) (U : k) : Poly K 6 :=
  C (algebraMap k K U)*rename (fun i : Fin 3 ↦ (i.castAdd 1).castAdd 2) (geometric P)

theorem graph_mem (P : Poly k 3) (U : k) (w : Vec K 4) (y : Vec K 6) :
    y ∈ ratioGraph P U w ↔ eval y denominator ≠ 0 ∧
      y 4 = eval y (numerator P U)/eval y denominator + eval y (offset w) ∧ y 5=1 := by
  have den : eval y denominator = y 3*(1-y 3) := by simp [denominator]
  have N : eval y (numerator P U) = algebraMap k K U*eval (front (n:=1) (front (m:=4) (n:=2) y)) (geometric P) := by
    simp only [numerator,map_mul,eval_C,eval_rename]; rfl
  have off : eval y (offset w) = dot (front (n:=1) w) (front (n:=1) (front (m:=4) (n:=2) y)) - w 3*y 3 := by
    simp [offset,dot,Fin.sum_univ_succ,front,add_assoc]
  have h : eval y denominator ≠ 0 ↔ y 3≠0 ∧ y 3≠1 := by rw [den,mul_ne_zero_iff,sub_ne_zero]; tauto
  change ((y 3≠0 ∧ y 3≠1) ∧ back (m:=4) y= ![_,1]) ↔ _
  rw [h,off,N,den]
  constructor
  · rintro ⟨hy,v⟩
    exact ⟨hy,(congrFun v 0).trans (by simp [ratioPhase,add_sub_assoc];rfl),congrFun v 1⟩
  · rintro ⟨hy,v,u⟩
    refine ⟨hy,funext fun j ↦ ?_⟩
    fin_cases j
    · exact v.trans (by simp [ratioPhase,add_sub_assoc];rfl)
    · exact u

theorem graph_principal (P : Poly k 3) (U : k) (w : Vec K 4) (y : zeroLocus K (vanishingIdeal K (ratioGraph P U w))) :
    y.val ∈ ratioGraph P U w ↔ eval y.val denominator ≠ 0 := by
  constructor
  · exact fun h ↦ ((graph_mem P U w _).mp h).1
  · intro d
    let f := ((X 4-offset w)*denominator-numerator P U)
    have hf : f∈vanishingIdeal K (ratioGraph P U w) := by
      intro x hx
      obtain ⟨nd,eq,_⟩ := (graph_mem P U w x).mp hx
      change eval x f=0
      simp only [f,map_sub,map_mul,eval_X,eq,add_sub_cancel_right,div_mul_cancel₀ _ nd,sub_self]
    have hu : (X 5-1 : Poly K 6) ∈ vanishingIdeal K (ratioGraph P U w) := by
      intro x hx
      change eval x (X 5-1) = 0
      simpa only [map_sub,eval_X,map_one,sub_eq_zero] using ((graph_mem P U w x).mp hx).2.2
    have eq := y.property f hf
    have u := y.property _ hu
    change eval y.val f=0 at eq
    change eval y.val (X 5-1)=0 at u
    simp only [f,map_sub,map_mul,eval_X,sub_eq_zero] at eq
    apply (graph_mem P U w y.val).mpr
    exact ⟨d,by rw [←eq,mul_div_cancel_right₀ _ d,sub_add_cancel],by simpa only [map_sub,eval_X,map_one,sub_eq_zero] using u⟩

theorem graph_complexity (P : Poly k 3) (deg : P.totalDegree≤3) (U : k) (w : Vec K 4) :
    complexity (ratioGraph P U w) (49+49+49*49) := by
  exact complexity_nullary ((ratioPhase P U).geometricFibre w) ((ratioPhase P U).geometricFibre_bounded (phase_bounded P deg U) w)

theorem graph_nonempty (P : Poly k 3) (U : k) (w : Vec K 4) : (ratioGraph P U w).Nonempty := by
  obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
  let x : Vec K 4 := ![0,0,0,r]
  have good : x ∈ (ratioPhase P U).domain w := by
    change r≠0 ∧ r≠1
    simpa using hr
  exact ⟨_,section_mem _ _ _ x good⟩

def fixedTwists (P : Poly k 3) (U : k) : Twists k 0 6 4 where
  domain _ := ratioGraph P U 0
  phase := X ((4 : Fin 6).natAdd 0)
  outputs := ![X ((0:Fin 6).natAdd 0), X ((1:Fin 6).natAdd 0), X ((2:Fin 6).natAdd 0), -X ((3:Fin 6).natAdd 0)]

theorem fixedOutput (P : Poly k 3) (U : k) (z : Vec K 0) (y : Vec K 6) :
    (fixedTwists P U).D z y= ![y 0,y 1,y 2,-y 3] := by
  funext i
  fin_cases i <;> simp [Twists.D,fixedTwists,geometric,-Fin.natAdd_eq_addNat]
  · exact Fin.append_right z y 0
  · exact Fin.append_right z y 1
  · exact Fin.append_right z y 2
  · exact Fin.append_right z y 3

theorem fixedValue (P : Poly k 3) (U : k) (w : Vec K 4) (y : Vec K 6) :
    (fixedTwists P U).family.value (Fin.append (0:Vec K 0) w) y=eval y (X 4+offset w) := by
  simp only [Twists.family,fixedOutput]
  change eval (Fin.append _ y) (geometric (X ((4:Fin 6).natAdd 0))) + _ = _
  rw [show back (m:=0) (Fin.append (0:Vec K 0) w)=w from funext (Fin.append_right _ _)]
  have ap (z : Vec K 0) : Fin.append z y 4 = y 4 := Fin.append_right z y (4 : Fin 6)
  simp [offset,geometric,dot,Fin.sum_univ_succ,-Fin.natAdd_eq_addNat,ap]
  ring

theorem fixedFinite (P : Poly k 3) (U : k) : (fixedTwists P U).finiteFibres := by
  intro z w
  apply Set.Subsingleton.finite
  intro x hx y hy
  obtain ⟨xd,xx⟩ := hx
  obtain ⟨yd,yy⟩ := hy
  have eq : (fixedTwists P U).D z x=(fixedTwists P U).D z y := Set.mem_singleton_iff.mp xx |>.trans (Set.mem_singleton_iff.mp yy).symm
  rw [fixedOutput,fixedOutput] at eq
  have fr : front (m:=4) (n:=2) x = front (m:=4) (n:=2) y := by
    funext j
    fin_cases j
    · exact congrFun eq 0
    · exact congrFun eq 1
    · exact congrFun eq 2
    · exact neg_inj.mp (congrFun eq 3)
  exact (section_front _ _ _ xd).symm.trans ((congrArg _ fr).trans (section_front _ _ _ yd))

theorem fixedSize : ∃ b, ∀ (k : Type) [Field k] (P : Poly k 3), P.totalDegree≤3 → ∀ U : k,
    (fixedTwists P U).size b := by
  obtain ⟨b,H⟩ := polynomialTwists_size 0 6 4 (6+(49+49+49*49)) 1
  refine ⟨b,?_⟩
  intro k _ P deg U
  apply H _ _ rfl
  · exact (graph_complexity P deg U 0).pullCoordinates (Fin.natAdd 0)
  · simp [fixedTwists]
  · intro i; fin_cases i <;> simp [fixedTwists]
  · intro σ z x
    have d := (Deligne.phaseCoordinateGraph_definedOver (ratioPhase P U) (phase_definedOver P U)) σ 0 x
    change extendVec σ.toRingHom x ∈ (Deligne.phaseCoordinateGraph (ratioPhase P U)).domain 0 ↔ x∈(Deligne.phaseCoordinateGraph (ratioPhase P U)).domain 0
    simpa only [show extendVec σ.toRingHom (0:Vec (Alg k) 4)=0 from funext fun _ ↦ map_zero _] using d.1

end DimensionGrowth.CubicRatio
