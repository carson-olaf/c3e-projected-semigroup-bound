module

/-
  C3eRecord.CertData
  ==================
  Aggregates the 16 kernel-checked chunks (`13,098` positive symmetric terms)
  together with the zero term (`d = 0`), proving exact count `N = 10^24`,
  exact cost `L_a = L_b = L`, `k = 26,197` distinct differences, and the final
  pure-`Nat` exponent inequality `C_3e > 1.2725583638973`.
  Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

public import C3eRecord.CertTypes
public import C3eRecord.CertChunks.Chunk00
public import C3eRecord.CertChunks.Chunk01
public import C3eRecord.CertChunks.Chunk02
public import C3eRecord.CertChunks.Chunk03
public import C3eRecord.CertChunks.Chunk04
public import C3eRecord.CertChunks.Chunk05
public import C3eRecord.CertChunks.Chunk06
public import C3eRecord.CertChunks.Chunk07
public import C3eRecord.CertChunks.Chunk08
public import C3eRecord.CertChunks.Chunk09
public import C3eRecord.CertChunks.Chunk10
public import C3eRecord.CertChunks.Chunk11
public import C3eRecord.CertChunks.Chunk12
public import C3eRecord.CertChunks.Chunk13
public import C3eRecord.CertChunks.Chunk14
public import C3eRecord.CertChunks.Chunk15

@[expose] public section

namespace C3eRecord

def K_POS : Nat := 13098
def K_ALL : Nat := 26197

def n0 : Nat := 36775419565926106927084
def E0 : Nat := 87900845609980879931

def allPosTree : TermTree := (.node (.node (.node (.node chunkTree00 chunkTree01) (.node chunkTree02 chunkTree03)) (.node (.node chunkTree04 chunkTree05) (.node chunkTree06 chunkTree07))) (.node (.node (.node chunkTree08 chunkTree09) (.node chunkTree10 chunkTree11)) (.node (.node chunkTree12 chunkTree13) (.node chunkTree14 chunkTree15))))

def allPosSummary : ChunkSummary :=
  { ok := true
    len := 13098
    minD := 1
    maxD := 13104
    sumNd := 481612290217036946536458
    sumCost := 16933370200635035117298054925
    sumNdEd := 83969965579793505969538013503834031304927084 }

theorem allPosTree_eval : evalTree allPosTree = allPosSummary := by
  unfold allPosTree
  simp only [evalTree, chunkEval00, chunkEval01, chunkEval02, chunkEval03, chunkEval04, chunkEval05, chunkEval06, chunkEval07, chunkEval08, chunkEval09, chunkEval10, chunkEval11, chunkEval12, chunkEval13, chunkEval14, chunkEval15]
  rfl

theorem allPosTree_ok : (evalTree allPosTree).ok = true := by
  rw [allPosTree_eval]; rfl

theorem allPosTree_size : allPosTree.size = K_POS := by
  rw [TermTree.size_eq_len, allPosTree_eval]; rfl

theorem zero_term_pos : 0 < n0 := by decide
theorem zero_term_exp_ok : n0 * fpExp2HiFast E0 ≤ N * FP := by decide

theorem total_count_eq : n0 + 2 * (evalTree allPosTree).sumNd = N := by
  rw [allPosTree_eval]; rfl

theorem total_cost_eq : (evalTree allPosTree).sumCost = L := by
  rw [allPosTree_eval]; rfl

def TOTAL_SUM_NE : Nat := 171172521637093752732182384761955955385805372

theorem total_sum_nE_eq : n0 * E0 + 2 * (evalTree allPosTree).sumNdEd = TOTAL_SUM_NE := by
  rw [allPosTree_eval]; rfl

/-- Pure-`Nat` type-counting overhead: `(N + 1) ≤ 2^80`. -/
theorem N_succ_le_pow2_80 : N + 1 ≤ 2 ^ 80 := by decide

/-- Exact final exponent comparison proving `C_3e > 12725583638973 / 10^13 = 1.2725583638973`. -/
def NUM_EXP : Nat := TOTAL_SUM_NE - 80 * K_ALL * S_SCALE
def DEN_EXP : Nat := 2 * L * E_y + N * E_Z

theorem total_sum_nE_ge_overhead : 80 * K_ALL * S_SCALE ≤ TOTAL_SUM_NE := by decide

theorem final_exp_ineq_14 :
    10000000000000 * NUM_EXP > 12725583638973 * DEN_EXP := by decide

theorem final_exp_ineq_12 :
    100000000000 * NUM_EXP > 127255836389 * DEN_EXP := by decide

end C3eRecord
