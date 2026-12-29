needs "arm/proofs/base.ml";;

let swap_mc = new_definition `swap_mc = [
    word 0x00; word 0x00; word 0x01; word 0xca; // eor x0, x0, x1
    word 0x01; word 0x00; word 0x01; word 0xca; // eor x1, x0, x1
    word 0x00; word 0x00; word 0x01; word 0xca  // eor x0, x0, x1
  ]:((8)word)list`;;

let EXEC = ARM_MK_EXEC_RULE swap_mc;;

let SWAP_SPEC = prove(
  `forall pc a b.
  ensures arm
    // Precondition
    (\s. aligned_bytes_loaded s (word pc) swap_mc /\
         read PC s = word pc /\
         read X0 s = word a /\
         read X1 s = word b)
    // Postcondition
    (\s. read PC s = word (pc+12) /\
         read X0 s = word b /\
         read X1 s = word a)
    // Registers (and memory locations) that may change after execution
    (MAYCHANGE [PC;X0;X1])`,

  (* Strips the outermost universal quantifier from the conclusion of a goal *)
  REPEAT STRIP_TAC THEN
  (* Start symbolic execution with state 's0' *)
  ENSURES_INIT_TAC "s0" THEN

  (* Symbolically run three instructions *)
  ARM_STEPS_TAC EXEC (1--3) THEN
  (* Try to prove the postcondition and frame as much as possible *)
  ENSURES_FINAL_STATE_TAC THEN

  ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_BITWISE_RULE);;
